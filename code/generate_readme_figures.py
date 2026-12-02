#!/usr/bin/env python3
"""
Generate publication-grade SVG explanatory figures for README.md and EXPLAINER.md
from certified interval enclosures and high-accuracy numerical evaluations.

Outputs (written to ../figures/ relative to this script):
  1. fig1_modular_rank_inversions.svg     - Certified Delta_M^*(r) for M=10, 14 (Cor. 2.6)
  2. fig2_sigma3_defect_and_smoothing.svg - Numerical Sigma_3(h)-h vs Endpoint Smoothing Law (Thm 2.11)
  3. fig3_verification_and_scope_map.svg  - Architecture & Honest Verification Map (v2.3.1)

Dependencies: Python 3 stdlib + NumPy only (no matplotlib required).
"""

import math
import os
from pathlib import Path
import xml.etree.ElementTree as ET
import numpy as np

FONT_STACK = "-apple-system, BlinkMacSystemFont, 'Segoe UI', Helvetica, Arial, sans-serif"
MONO_STACK = "'SFMono-Regular', Consolas, 'Liberation Mono', Menlo, monospace"

# =============================================================================
# Certified values & float64 helpers (matching certify_corollary23.py & verify_adversarial_stress.py)
# =============================================================================

# Midpoints certified to +/- 4.5e-5 by code/certify_corollary23.py (60-digit directed rounding)
DELTA_M6_2 = 0.6260852874
DELTA_M10 = [
    (0, 0.000000, "#3"),
    (2, +0.543324, "#1"),
    (4, -0.184755, "#4"),
    (6, +0.184755, "#2"),
    (8, -0.543324, "#5"),
]
DELTA_M14 = [
    (0, 0.000000, "#4"),
    (2, +0.180636, "#2"),
    (4, +0.132798, "#3"),
    (6, +0.313434, "#1"),
    (8, -0.313434, "#7"),
    (10, -0.132798, "#5"),
    (12, -0.180636, "#6"),
]

EULER_GAMMA = 0.5772156649015328606
C_MS = -(EULER_GAMMA + math.log(2.0 * math.pi))  # -2.4150927313...


def sieve_primes(limit: int):
    is_p = np.ones(limit + 1, dtype=bool)
    is_p[:2] = False
    for p in range(2, int(limit**0.5) + 1):
        if is_p[p]:
            is_p[p * p :: p] = False
    return np.nonzero(is_p)[0].tolist()


def compute_sigma3_and_smooth(max_m: int = 10000):
    """High-accuracy float64 evaluation (zeta-accelerated K_5) of Sigma_3(2m) and smooth Sigma_3^w(2m)."""
    primes = sieve_primes(max(max_m, 20000))
    p_ge5 = np.array([p for p in primes if p >= 5], dtype=np.float64)
    z2 = (math.pi**2 / 6.0) * (3.0 / 4.0) * (8.0 / 9.0)
    z3 = 1.2020569031595942854 * (7.0 / 8.0) * (26.0 / 27.0)
    z4 = (math.pi**4 / 90.0) * (15.0 / 16.0) * (80.0 / 81.0)
    fp = p_ge5 * (p_ge5 - 3.0) / ((p_ge5 - 1.0) * (p_ge5 - 2.0))
    gp = ((1.0 - p_ge5**-2) ** 2) * ((1.0 - p_ge5**-3) ** 6) * ((1.0 - p_ge5**-4) ** 15)
    K5 = float(np.prod(fp / gp)) / (z2**2 * z3**6 * z4**15)

    G = np.ones(max_m + 1, dtype=np.float64)
    spf = np.zeros(max_m + 1, dtype=np.int32)
    for p in primes:
        if p > max_m:
            break
        spf[p::p] = np.where(spf[p::p] == 0, p, spf[p::p])
        if p >= 5:
            G[p::p] *= (p - 2.0) / (p - 3.0)

    def get_w_arr(m: int):
        W = G[1:m] * G[m - 1 : 0 : -1]
        pf5 = []
        tmp = m
        while tmp > 1:
            p = int(spf[tmp])
            if p >= 5:
                pf5.append(p)
            while tmp % p == 0:
                tmp //= p
        Cm5 = 2.0 * K5
        for p in pf5:
            Cm5 *= 1.0 + 1.0 / ((p - 1.0) * (p - 3.0))
            corr = ((p - 1.0) * (p - 3.0) ** 2) / ((p - 2.0) ** 3)
            W[p - 1 :: p] *= corr
        if m % 3 == 0:
            W *= 0.75 * Cm5
            W[2::3] *= 2.0
        else:
            r = m % 3
            mask = np.zeros(m - 1, dtype=np.float64)
            mask[2::3] = 1.0
            mask[r - 1 :: 3] = 1.0
            W *= mask * (1.5 * Cm5)
        return W

    # Log-balanced sample across [10..max_m] with balanced mod-3 triples (m0, m0+1, m0+2)
    base_ms = sorted(set(int(round(v)) for v in np.geomspace(10, max_m - 2, 165)))
    ms_set = set()
    for b in base_ms:
        b3 = max(9, (b // 3) * 3)
        for off in (0, 1, 2):
            if 10 <= b3 + off <= max_m:
                ms_set.add(b3 + off)
    ms = sorted(ms_set)
    rows = []
    for m in ms:
        h = 2 * m
        W = get_w_arr(m)
        t = np.arange(1, m, dtype=np.float64) / float(m)
        w_smooth = 30.0 * (t**2) * ((1.0 - t) ** 2)  # int=1, c_w=-2.5
        sig3_raw = float(np.sum(W))
        sig3_smooth = float(np.dot(w_smooth, W))
        defect_raw = sig3_raw - float(h)
        resid_R = defect_raw - (-math.log(h) + C_MS)
        resid_smooth = sig3_smooth - (float(h) - 2.5)
        rows.append((h, h % 6, defect_raw, resid_R, resid_smooth))
    return rows


def esc(s: str) -> str:
    return (
        s.replace("&", "&amp;")
        .replace("<", "&lt;")
        .replace(">", "&gt;")
        .replace('"', "&quot;")
    )


# =============================================================================
# Figure 1: Certified Modular Rank Inversions (M = 10 and M = 14)
# =============================================================================

def build_fig1() -> str:
    W, H = 1160, 560
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="920" height="444">',
        f'<rect x="1" y="1" width="{W-2}" height="{H-2}" rx="12" fill="#ffffff" stroke="#e2e8f0" stroke-width="1.5"/>',
        # Header
        f'<text x="40" y="44" font-family="{FONT_STACK}" font-size="22" font-weight="700" fill="#0f172a">'
        f'Certified Modular Rank Inversions in Conditional Singular Series (Corollary 2.6)</text>',
        f'<text x="40" y="68" font-family="{FONT_STACK}" font-size="13.5" fill="#475569">'
        f'Exact asymptotic residue-class bias &#x0394;&#x2098;*(r) in &#x03A3;&#x2083;(h) &#x2212; h + log h + &#x03B3; + log(2&#x03C0;), certified by 60-digit directed-rounding interval arithmetic</text>',
        f'<line x1="40" y1="84" x2="{W-40}" y2="84" stroke="#e2e8f0" stroke-width="1"/>',
    ]

    def draw_panel(px, py, pw, ph, title, subtitle, data, y_max, highlight_r=None, note_lines=None):
        p = []
        # Panel card
        p.append(f'<rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="10" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1"/>')
        p.append(f'<text x="{px+22}" y="{py+30}" font-family="{FONT_STACK}" font-size="16" font-weight="700" fill="#0f172a">{esc(title)}</text>')
        p.append(f'<text x="{px+22}" y="{py+50}" font-family="{FONT_STACK}" font-size="12" fill="#475569">{esc(subtitle)}</text>')

        # Plot region inside panel (extra breathing room at top & bottom for rank pills)
        gx = px + 68
        gy = py + 86
        gw = pw - 96
        gh = ph - 186
        y0 = gy + gh / 2.0

        def map_y(val):
            return y0 - (val / y_max) * (gh / 2.0)

        # Horizontal gridlines
        ticks = [-y_max, -y_max / 2.0, 0.0, y_max / 2.0, y_max]
        for tv in ticks:
            ty = map_y(tv)
            stroke = "#334155" if abs(tv) < 1e-9 else "#e2e8f0"
            sw = "1.4" if abs(tv) < 1e-9 else "1"
            dash = "" if abs(tv) < 1e-9 else ' stroke-dasharray="4,4"'
            p.append(f'<line x1="{gx}" y1="{ty:.1f}" x2="{gx+gw}" y2="{ty:.1f}" stroke="{stroke}" stroke-width="{sw}"{dash}/>')
            lbl = f"{tv:+.2f}" if abs(tv) > 1e-9 else "0.00"
            p.append(f'<text x="{gx-10}" y="{ty+4:.1f}" text-anchor="end" font-family="{MONO_STACK}" font-size="11.5" fill="#475569">{lbl}</text>')

        # Y-axis title
        p.append(
            f'<text x="{px+19}" y="{y0:.1f}" text-anchor="middle" font-family="{FONT_STACK}" font-size="12" font-weight="600" fill="#334155" '
            f'transform="rotate(-90 {px+19} {y0:.1f})">&#x0394;*(r)</text>'
        )

        # Bars
        n = len(data)
        slot = gw / n
        bw = min(52.0, slot * 0.56)
        for idx, (r_val, val, rank_lbl) in enumerate(data):
            cx = gx + (idx + 0.5) * slot
            bx = cx - bw / 2.0
            by = map_y(val)
            if abs(val) < 1e-9:
                p.append(f'<rect x="{bx:.1f}" y="{y0-3:.1f}" width="{bw:.1f}" height="6" rx="2" fill="#64748b"/>')
                p.append(f'<rect x="{cx-15:.1f}" y="{y0-30:.1f}" width="30" height="18" rx="9" fill="#e2e8f0"/>')
                p.append(f'<text x="{cx:.1f}" y="{y0-17.5:.1f}" text-anchor="middle" font-family="{FONT_STACK}" font-size="10.5" font-weight="700" fill="#334155">{rank_lbl}</text>')
                p.append(f'<text x="{cx:.1f}" y="{y0+18:.1f}" text-anchor="middle" font-family="{MONO_STACK}" font-size="10.5" fill="#475569">0.000</text>')
            elif val > 0:
                bh = y0 - by
                is_hi = (highlight_r is not None and r_val == highlight_r)
                fill = "#1d4ed8" if not is_hi else "#0f766e"
                stroke_bar = "#f59e0b" if is_hi else "none"
                sw_bar = "2.5" if is_hi else "0"
                p.append(f'<rect x="{bx:.1f}" y="{by:.1f}" width="{bw:.1f}" height="{bh:.1f}" rx="4" fill="{fill}" stroke="{stroke_bar}" stroke-width="{sw_bar}"/>')
                p.append(f'<text x="{cx:.1f}" y="{by-5:.1f}" text-anchor="middle" font-family="{MONO_STACK}" font-size="10.5" font-weight="600" fill="{fill}">{val:+.3f}</text>')
                pill_fill = "#fef3c7" if is_hi else "#dbeafe"
                pill_text = "#92400e" if is_hi else "#1e40af"
                p.append(f'<rect x="{cx-15:.1f}" y="{by-36:.1f}" width="30" height="18" rx="9" fill="{pill_fill}" stroke="{"#f59e0b" if is_hi else "none"}" stroke-width="1"/>')
                p.append(f'<text x="{cx:.1f}" y="{by-23.5:.1f}" text-anchor="middle" font-family="{FONT_STACK}" font-size="10.5" font-weight="700" fill="{pill_text}">{rank_lbl}</text>')
            else:
                bh = by - y0
                fill = "#dc2626"
                p.append(f'<rect x="{bx:.1f}" y="{y0:.1f}" width="{bw:.1f}" height="{bh:.1f}" rx="4" fill="{fill}"/>')
                p.append(f'<text x="{cx:.1f}" y="{by+13:.1f}" text-anchor="middle" font-family="{MONO_STACK}" font-size="10.5" font-weight="600" fill="{fill}">{val:+.3f}</text>')
                p.append(f'<rect x="{cx-15:.1f}" y="{by+17:.1f}" width="30" height="18" rx="9" fill="#fee2e2"/>')
                p.append(f'<text x="{cx:.1f}" y="{by+29.5:.1f}" text-anchor="middle" font-family="{FONT_STACK}" font-size="10.5" font-weight="700" fill="#991b1b">{rank_lbl}</text>')

            # X-axis residue label clearly below bottom gridline & rank pills
            p.append(f'<text x="{cx:.1f}" y="{gy+gh+36:.1f}" text-anchor="middle" font-family="{FONT_STACK}" font-size="12.5" font-weight="700" fill="#0f172a">r = {r_val}</text>')

        # Bottom callout box inside panel
        if note_lines:
            ny = py + ph - 52
            p.append(f'<rect x="{px+18}" y="{ny}" width="{pw-36}" height="40" rx="7" fill="#ffffff" stroke="#cbd5e1" stroke-width="1"/>')
            for i, line in enumerate(note_lines):
                p.append(f'<text x="{px+28}" y="{ny+16+i*15.5:.1f}" font-family="{FONT_STACK}" font-size="11.3" fill="#1e293b">{esc(line)}</text>')
        return "\n".join(p)

    parts.append(
        draw_panel(
            40, 102, 515, 414,
            "Modulo M = 10  (5 even residue classes)",
            "Certified order:  2 > 6 > 0 > 4 > 8   (min gap / err >= 4,030x)",
            DELTA_M10,
            y_max=0.72,
            highlight_r=None,
            note_lines=[
                "Exact odd mirror antisymmetry: Delta_10*(10 - r) = -Delta_10*(r).",
                "Class r = 2 (+0.5433) and r = 6 (+0.1848) strictly outrank r = 0, 4, 8.",
            ],
        )
    )
    parts.append(
        draw_panel(
            585, 102, 535, 414,
            "Modulo M = 14  (7 even residue classes)",
            "Certified order:  6 > 2 > 4 > 0 > 10 > 12 > 8   (min gap / err >= 845x)",
            DELTA_M14,
            y_max=0.44,
            highlight_r=6,
            note_lines=[
                "Rank inversion highlight: r = 6 (#1, +0.3134) beats r = 2 (#2, +0.1806)!",
                "Driven by exact q = 3 Euler-factor vanishing for Legendre symbol (./7).",
            ],
        )
    )

    # Footer
    parts.append(
        f'<text x="40" y="{H-18}" font-family="{FONT_STACK}" font-size="11.3" fill="#64748b">'
        f'Source: code/certify_corollary23.py (P = 50,000, 60-digit outward rounding; uncertainty &#xB1;4.5&#xD7;10&#x207B;&#x2075;). '
        f'Modulo 30 (15 classes) is also strictly certified (gap/err &#x2265; 444&#xD7;).</text>'
    )
    parts.append("</svg>")
    return "\n".join(parts)


# =============================================================================
# Figure 2: Float64 numerical Sigma_3(h) - h vs Endpoint Smoothing Law (Thm 2.11)
# =============================================================================

def build_fig2(rows) -> str:
    W, H = 1160, 560
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="920" height="444">',
        f'<rect x="1" y="1" width="{W-2}" height="{H-2}" rx="12" fill="#ffffff" stroke="#e2e8f0" stroke-width="1.5"/>',
        f'<text x="40" y="44" font-family="{FONT_STACK}" font-size="22" font-weight="700" fill="#0f172a">'
        f'Pointwise &#x2212;log h Defect, Modular Bias R(h), and the Endpoint Smoothing Law (Theorem 2.11)</text>',
        f'<text x="40" y="68" font-family="{FONT_STACK}" font-size="13.5" fill="#475569">'
        f'Float64 numerical evaluation (&#x03B6;-accelerated K&#x2085;) for even h &#x2208; [20, 20000]: smoothing the two endpoints removes &#x2212;log h and the O(1) bias</text>',
        f'<line x1="40" y1="84" x2="{W-40}" y2="84" stroke="#e2e8f0" stroke-width="1"/>',
    ]

    COLORS = {2: "#2563eb", 0: "#64748b", 4: "#dc2626"}
    log_min = math.log10(18.0)
    log_max = math.log10(22000.0)

    def x_map(h_val, gx, gw):
        return gx + (math.log10(h_val) - log_min) / (log_max - log_min) * gw

    # --- LEFT PANEL: Raw Sigma_3(h) - h ---
    px1, py1, pw1, ph1 = 40, 102, 530, 412
    gx1, gy1, gw1, gh1 = px1 + 66, py1 + 76, pw1 - 88, ph1 - 140
    ymin1, ymax1 = -13.5, -4.0

    def y_map1(val):
        return gy1 + (ymax1 - val) / (ymax1 - ymin1) * gh1

    parts.append(f'<rect x="{px1}" y="{py1}" width="{pw1}" height="{ph1}" rx="10" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1"/>')
    parts.append(f'<text x="{px1+22}" y="{py1+30}" font-family="{FONT_STACK}" font-size="16" font-weight="700" fill="#0f172a">A. Sharp Indicator Window (w &#x2261; 1)</text>')
    parts.append(f'<text x="{px1+22}" y="{py1+50}" font-family="{FONT_STACK}" font-size="12" fill="#475569">&#x03A3;&#x2083;(h) &#x2212; h follows &#x2212;log h + C_MS and splits into three h mod 6 bands</text>')

    parts.append(f'<rect x="{gx1}" y="{gy1}" width="{gw1}" height="{gh1}" fill="#ffffff" stroke="#cbd5e1" stroke-width="1"/>')

    for yv in [-13, -12, -11, -10, -9, -8, -7, -6, -5, -4]:
        yy = y_map1(yv)
        parts.append(f'<line x1="{gx1}" y1="{yy:.1f}" x2="{gx1+gw1}" y2="{yy:.1f}" stroke="#e2e8f0" stroke-width="1"/>')
        if yv in [-13, -11, -9, -7, -5]:
            parts.append(f'<text x="{gx1-8}" y="{yy+4:.1f}" text-anchor="end" font-family="{MONO_STACK}" font-size="11" fill="#475569">{yv}</text>')

    for xv in [20, 50, 100, 200, 500, 1000, 2000, 5000, 10000, 20000]:
        xx = x_map(xv, gx1, gw1)
        parts.append(f'<line x1="{xx:.1f}" y1="{gy1}" x2="{xx:.1f}" y2="{gy1+gh1}" stroke="#f1f5f9" stroke-width="1"/>')
        if xv in [20, 100, 500, 2000, 20000]:
            lbl = "20k" if xv == 20000 else ("2k" if xv == 2000 else str(xv))
            parts.append(f'<text x="{xx:.1f}" y="{gy1+gh1+17}" text-anchor="middle" font-family="{MONO_STACK}" font-size="11" fill="#475569">{lbl}</text>')

    parts.append(f'<text x="{gx1+gw1/2:.1f}" y="{gy1+gh1+35}" text-anchor="middle" font-family="{FONT_STACK}" font-size="12" font-weight="600" fill="#334155">Even gap h (log scale)</text>')
    parts.append(f'<text x="{px1+19}" y="{gy1+gh1/2:.1f}" text-anchor="middle" font-family="{FONT_STACK}" font-size="12" font-weight="600" fill="#334155" transform="rotate(-90 {px1+19} {gy1+gh1/2:.1f})">&#x03A3;&#x2083;(h) &#x2212; h</text>')

    for h, mod6, defect_raw, resid_R, resid_smooth in rows:
        if ymin1 <= defect_raw <= ymax1:
            xx = x_map(h, gx1, gw1)
            yy = y_map1(defect_raw)
            parts.append(f'<circle cx="{xx:.1f}" cy="{yy:.1f}" r="2.3" fill="{COLORS[mod6]}" fill-opacity="0.72"/>')

    curve_hs = [20, 50, 120, 300, 800, 2000, 5000, 10000, 20000]
    pts_base = " ".join(f"{x_map(hv, gx1, gw1):.1f},{y_map1(-math.log(hv)+C_MS):.1f}" for hv in curve_hs)
    pts_hi = " ".join(f"{x_map(hv, gx1, gw1):.1f},{y_map1(-math.log(hv)+C_MS+DELTA_M6_2):.1f}" for hv in curve_hs)
    pts_lo = " ".join(f"{x_map(hv, gx1, gw1):.1f},{y_map1(-math.log(hv)+C_MS-DELTA_M6_2):.1f}" for hv in curve_hs)
    parts.append(f'<polyline points="{pts_hi}" fill="none" stroke="#1d4ed8" stroke-width="1.6" stroke-dasharray="5,4"/>')
    parts.append(f'<polyline points="{pts_lo}" fill="none" stroke="#b91c1c" stroke-width="1.6" stroke-dasharray="5,4"/>')
    parts.append(f'<polyline points="{pts_base}" fill="none" stroke="#0f172a" stroke-width="2.0"/>')

    # Legend inside Left Panel (top-right)
    lx, ly = gx1 + gw1 - 196, gy1 + 10
    parts.append(f'<rect x="{lx}" y="{ly}" width="186" height="86" rx="6" fill="#ffffff" fill-opacity="0.93" stroke="#cbd5e1" stroke-width="1"/>')
    leg_items = [
        ("#2563eb", "h &#x2261; 2 (mod 6)  [+&#x0394;&#x2086;* = +0.626]"),
        ("#64748b", "h &#x2261; 0 (mod 6)  [&#x0394;&#x2086;* = 0.000]"),
        ("#dc2626", "h &#x2261; 4 (mod 6)  [&#x2212;&#x0394;&#x2086;* = &#x2212;0.626]"),
    ]
    for i, (col, txt) in enumerate(leg_items):
        parts.append(f'<circle cx="{lx+14}" cy="{ly+18+i*18}" r="3.8" fill="{col}"/>')
        parts.append(f'<text x="{lx+24}" y="{ly+22+i*18}" font-family="{FONT_STACK}" font-size="10.5" fill="#1e293b">{txt}</text>')
    parts.append(f'<line x1="{lx+8}" y1="{ly+73}" x2="{lx+21}" y2="{ly+73}" stroke="#0f172a" stroke-width="2"/>')
    parts.append(f'<text x="{lx+26}" y="{ly+77}" font-family="{FONT_STACK}" font-size="10.5" fill="#0f172a">&#x2212;log h &#x2212; (&#x03B3; + log 2&#x03C0;)</text>')

    # --- RIGHT PANEL: Smooth Window Collapse vs Raw R(h) ---
    px2, py2, pw2, ph2 = 590, 102, 530, 412
    gx2, gy2, gw2, gh2 = px2 + 66, py2 + 76, pw2 - 88, ph2 - 140
    ymin2, ymax2 = -2.2, 2.2

    def y_map2(val):
        return gy2 + (ymax2 - val) / (ymax2 - ymin2) * gh2

    parts.append(f'<rect x="{px2}" y="{py2}" width="{pw2}" height="{ph2}" rx="10" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1"/>')
    parts.append(f'<text x="{px2+22}" y="{py2+30}" font-family="{FONT_STACK}" font-size="16" font-weight="700" fill="#0f172a">B. Smooth Window w(t) = 30t&#x00B2;(1&#x2212;t)&#x00B2;  (Thm 2.11(7))</text>')
    parts.append(f'<text x="{px2+22}" y="{py2+50}" font-family="{FONT_STACK}" font-size="12" fill="#475569">Residual &#x03A3;&#x2083;^w(h) &#x2212; (h &#x2212; 2.5) collapses to 0; ghost dots show raw R(h)</text>')

    parts.append(f'<rect x="{gx2}" y="{gy2}" width="{gw2}" height="{gh2}" fill="#ffffff" stroke="#cbd5e1" stroke-width="1"/>')

    for yv in [-2.0, -1.0, 0.0, 1.0, 2.0]:
        yy = y_map2(yv)
        stroke = "#334155" if abs(yv) < 1e-9 else "#e2e8f0"
        sw = "1.4" if abs(yv) < 1e-9 else "1"
        parts.append(f'<line x1="{gx2}" y1="{yy:.1f}" x2="{gx2+gw2}" y2="{yy:.1f}" stroke="{stroke}" stroke-width="{sw}"/>')
        lbl = f"{yv:+.1f}" if abs(yv) > 1e-9 else "0.0"
        parts.append(f'<text x="{gx2-8}" y="{yy+4:.1f}" text-anchor="end" font-family="{MONO_STACK}" font-size="11" fill="#475569">{lbl}</text>')

    for xv in [20, 50, 100, 200, 500, 1000, 2000, 5000, 10000, 20000]:
        xx = x_map(xv, gx2, gw2)
        parts.append(f'<line x1="{xx:.1f}" y1="{gy2}" x2="{xx:.1f}" y2="{gy2+gh2}" stroke="#f1f5f9" stroke-width="1"/>')
        if xv in [20, 100, 500, 2000, 20000]:
            lbl = "20k" if xv == 20000 else ("2k" if xv == 2000 else str(xv))
            parts.append(f'<text x="{xx:.1f}" y="{gy2+gh2+17}" text-anchor="middle" font-family="{MONO_STACK}" font-size="11" fill="#475569">{lbl}</text>')

    parts.append(f'<text x="{gx2+gw2/2:.1f}" y="{gy2+gh2+35}" text-anchor="middle" font-family="{FONT_STACK}" font-size="12" font-weight="600" fill="#334155">Even gap h (log scale)</text>')
    parts.append(f'<text x="{px2+19}" y="{gy2+gh2/2:.1f}" text-anchor="middle" font-family="{FONT_STACK}" font-size="12" font-weight="600" fill="#334155" transform="rotate(-90 {px2+19} {gy2+gh2/2:.1f})">Residual around main term</text>')

    for h, mod6, defect_raw, resid_R, resid_smooth in rows:
        if ymin2 <= resid_R <= ymax2:
            xx = x_map(h, gx2, gw2)
            yy = y_map2(resid_R)
            parts.append(f'<circle cx="{xx:.1f}" cy="{yy:.1f}" r="2.0" fill="{COLORS[mod6]}" fill-opacity="0.18"/>')

    max_smooth_ge4000 = 0.0
    for h, mod6, defect_raw, resid_R, resid_smooth in rows:
        if h >= 4000:
            max_smooth_ge4000 = max(max_smooth_ge4000, abs(resid_smooth))
        if ymin2 <= resid_smooth <= ymax2:
            xx = x_map(h, gx2, gw2)
            yy = y_map2(resid_smooth)
            parts.append(f'<circle cx="{xx:.1f}" cy="{yy:.1f}" r="2.4" fill="#0f766e" fill-opacity="0.88"/>')

    # Mini inset box (top-right of Panel B)
    ix, iy, iw, ih = gx2 + gw2 - 156, gy2 + 10, 146, 76
    parts.append(f'<rect x="{ix}" y="{iy}" width="{iw}" height="{ih}" rx="6" fill="#ffffff" fill-opacity="0.96" stroke="#cbd5e1" stroke-width="1"/>')
    parts.append(f'<text x="{ix+iw/2:.1f}" y="{iy+14}" text-anchor="middle" font-family="{FONT_STACK}" font-size="10" font-weight="700" fill="#334155">Window shape on [0, 1]</text>')
    bx0, by0, bw0, bh0 = ix + 16, iy + 62, iw - 32, 38
    parts.append(f'<line x1="{bx0}" y1="{by0}" x2="{bx0+bw0}" y2="{by0}" stroke="#94a3b8" stroke-width="1"/>')
    y_flat = by0 - (1.0 / 2.0) * bh0
    parts.append(f'<polyline points="{bx0},{by0} {bx0},{y_flat:.1f} {bx0+bw0},{y_flat:.1f} {bx0+bw0},{by0}" fill="none" stroke="#94a3b8" stroke-width="1.4" stroke-dasharray="3,2"/>')
    bell_pts = []
    for k in range(41):
        tt = k / 40.0
        ww = 30.0 * (tt**2) * ((1.0 - tt) ** 2)
        bell_pts.append(f"{bx0 + tt * bw0:.1f},{by0 - (ww / 2.0) * bh0:.1f}")
    parts.append(f'<polyline points="{" ".join(bell_pts)}" fill="none" stroke="#0f766e" stroke-width="2.0"/>')
    parts.append(f'<text x="{bx0}" y="{by0+10}" text-anchor="middle" font-family="{MONO_STACK}" font-size="9" fill="#64748b">0</text>')
    parts.append(f'<text x="{bx0+bw0}" y="{by0+10}" text-anchor="middle" font-family="{MONO_STACK}" font-size="9" fill="#64748b">1</text>')

    # Callout badge inside Panel B bottom
    parts.append(f'<rect x="{gx2+10}" y="{gy2+gh2-50}" width="{gw2-20}" height="40" rx="6" fill="#f0fdfa" stroke="#0f766e" stroke-width="1"/>')
    parts.append(f'<text x="{gx2+18}" y="{gy2+gh2-33}" font-family="{FONT_STACK}" font-size="10.8" font-weight="700" fill="#115e59">Endpoint Smoothing Law (teal): &#x2212;log h &amp; mod-6 bias vanish!</text>')
    parts.append(f'<text x="{gx2+18}" y="{gy2+gh2-17}" font-family="{FONT_STACK}" font-size="10.4" fill="#134e4a">For h &#x2265; 4,000: max |err| = {max_smooth_ge4000:.4f} (O(h&#x207B;&#x00B9;&#x2044;&#x2078;&#x207A;&#x03B5;)); faint dots = raw R(h).</text>')

    parts.append(
        f'<text x="40" y="{H-18}" font-family="{FONT_STACK}" font-size="11.2" fill="#64748b">'
        f'Float64 numerical evaluation via code/generate_readme_figures.py ({len(rows)} even h in [20, 20,000]); '
        f'at primorial h = 60,060, verify_adversarial_stress.py [A2] gives |err| &lt; 0.015.</text>'
    )
    parts.append("</svg>")
    return "\n".join(parts)


# =============================================================================
# Figure 3: Architecture & Honest Verification Map (v2.3.1)
# =============================================================================

def build_fig3() -> str:
    W, H = 1160, 590
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="920" height="468">',
        f'<rect x="1" y="1" width="{W-2}" height="{H-2}" rx="12" fill="#ffffff" stroke="#e2e8f0" stroke-width="1.5"/>',
        f'<text x="40" y="42" font-family="{FONT_STACK}" font-size="22" font-weight="700" fill="#0f172a">'
        f'Architecture &amp; Honest Verification Map (Preprint v2.3.1)</text>',
        f'<text x="40" y="65" font-family="{FONT_STACK}" font-size="13.5" fill="#475569">'
        f'Exact scope boundary separating unconditional results, machine-checked Lean 4 / numerical certificates, human peer-review status, and conditional clauses</text>',
        f'<line x1="40" y1="80" x2="{W-40}" y2="80" stroke="#e2e8f0" stroke-width="1"/>',
    ]

    # Top Banner: Mathematical Object
    parts.append(f'<rect x="40" y="96" width="{W-80}" height="58" rx="10" fill="#eff6ff" stroke="#3b82f6" stroke-width="1.5"/>')
    parts.append(f'<text x="{W/2:.0f}" y="120" text-anchor="middle" font-family="{FONT_STACK}" font-size="15.5" font-weight="700" fill="#1e3a8a">'
                 f'Core Mathematical Object: Conditional Hardy&#x2013;Littlewood Singular Series &#x03A3;&#x2096;(h)  (k = m + 2 &#x2265; 3)</text>')
    parts.append(f'<text x="{W/2:.0f}" y="141" text-anchor="middle" font-family="{FONT_STACK}" font-size="12.2" fill="#1e40af">'
                 f'Proved directly on the arithmetic singular-series model itself &#x2014; transfer to actual prime gaps requires Uniform Hardy&#x2013;Littlewood (kept explicitly conditional)</text>')

    # Downward arrows from banner to 4 pillars
    pillar_xs = [40, 315, 590, 865]
    pw = 255
    for px in pillar_xs:
        cx = px + pw / 2.0
        parts.append(f'<line x1="{cx:.1f}" y1="154" x2="{cx:.1f}" y2="178" stroke="#94a3b8" stroke-width="1.8"/>')
        parts.append(f'<polygon points="{cx-5:.1f},174 {cx+5:.1f},174 {cx:.1f},182" fill="#94a3b8"/>')

    # Row 2: 4 Pillar Cards
    pillars = [
        (
            "1. Modular Bias &amp; Higher Orders",
            "Thms 2.2&#x2013;2.3, Cor. 2.6",
            "#dbeafe", "#1e40af",
            [
                "&#x2022; Exact &#x0394;_M*(r) for all even M &#x2265; 2",
                "&#x2022; Certified rank inversions:",
                "   mod 10, mod 14, and mod 30",
                "&#x2022; All-order m!&#x03A3;_{m+2} expansion",
                "&#x2022; Pointwise cumulant cancellation",
                "   (modular bias vanishes in m &#x2265; 2)",
            ],
        ),
        (
            "2. Primorial Extremal Growth",
            "Thm 2.10, Section 8",
            "#e0e7ff", "#3730a3",
            [
                "&#x2022; Effective fixed-r asymptotic:",
                "   &#x0394;_{P_x}*(2j&#x2080;) = e^&#x03B3; log x + O(...)",
                "&#x2022; Two-sided effective bounds:",
                "   e^&#x03B3; log x &#x2264; max &#x0394; &#x226A; (log 2x)^(3/2)",
                "&#x2022; Transfer cotangent transport",
                "&#x2022; Exact rational CRT idempotents",
            ],
        ),
        (
            "3. Pointwise 8/9 &amp; Smoothing",
            "Thms 2.11&#x2013;2.13, Sections 9&#x2013;10",
            "#dcfce7", "#166534",
            [
                "&#x2022; Self-contained all-even 8/9 bound",
                "   isolating &#x2212;log h (published refs)",
                "&#x2022; Endpoint Smoothing Law:",
                "   O(h^(-1/8+&#x03B5;)) for vanishing C^3 w",
                "&#x2022; Stretched-exp tail &amp; moments",
                "&#x2022; z-rough Brun-sieve transfer",
            ],
        ),
        (
            "4. 4-Point 3D &amp; Cutoffs",
            "Thms 7.1&#x2013;7.11, Section 11",
            "#f3e8ff", "#6b21a8",
            [
                "&#x2022; 6-case 3D DFT &amp; 15-term &#x03A0;&#x2084;",
                "&#x2022; Channel-2 modular sign reversal",
                "&#x2022; Power saving for R&#x2080;(1/H)",
                "&#x2022; Unconditional &#x03A9;_&#xB1;(H^(1/4)) osc.",
                "&#x2022; Thm 7.11 cutoffs &amp; pure-arith b&#x2080;",
                "&#x2022; 106-bit split-FFT up to H = 2^20",
            ],
        ),
    ]

    py_row2 = 184
    ph_row2 = 178
    for px, (title, ref, hdr_bg, hdr_fg, bullets) in zip(pillar_xs, pillars):
        parts.append(f'<rect x="{px}" y="{py_row2}" width="{pw}" height="{ph_row2}" rx="9" fill="#ffffff" stroke="#cbd5e1" stroke-width="1.2"/>')
        parts.append(f'<rect x="{px}" y="{py_row2}" width="{pw}" height="46" rx="9" fill="{hdr_bg}"/>')
        parts.append(f'<rect x="{px}" y="{py_row2+34}" width="{pw}" height="12" fill="{hdr_bg}"/>')
        parts.append(f'<text x="{px+12}" y="{py_row2+20}" font-family="{FONT_STACK}" font-size="13" font-weight="700" fill="{hdr_fg}">{title}</text>')
        parts.append(f'<text x="{px+12}" y="{py_row2+37}" font-family="{FONT_STACK}" font-size="11" font-weight="600" fill="{hdr_fg}" fill-opacity="0.85">{ref}</text>')
        for bi, b in enumerate(bullets):
            parts.append(f'<text x="{px+12}" y="{py_row2+66+bi*17.5:.1f}" font-family="{FONT_STACK}" font-size="11.2" fill="#1e293b">{b}</text>')

    # Row 3: 3 Verification & Honesty Layer Boxes
    py_row3 = 382
    ph_row3 = 168
    box_specs = [
        (
            40, 354,
            "#ecfdf5", "#10b981", "#065f46",
            "MACHINE-CHECKED CORE",
            "Lean 4 + Interval + Numerical Audits",
            [
                "&#x2713; Lean 4 v4.20.0: 194 theorems / 18 modules",
                "   (0 sorry, 0 admit, standard axioms only)",
                "&#x2713; m-D/2D/3D DFT, Montgomery&#x2013;Vaughan, Abel,",
                "   Weyl&#x2013;vdC A-process, Kuzmin&#x2013;Landau, vdC q=2",
                "&#x2713; 60-digit directed rounding (Cor. 2.6) &amp;",
                "   40-digit pure-arithmetic b&#x2080; enclosure",
                "&#x2713; 5 C + 4 Python checks (incl. H=2^20 diag.)",
            ],
        ),
        (
            408, 354,
            "#fffbeb", "#f59e0b", "#92400e",
            "HUMAN PEER REVIEW: PENDING",
            "151-Page Analytic Proof Body",
            [
                "&#x25CB; Written by a psychiatry researcher with",
                "   interactive multi-agent AI collaboration",
                "&#x25CB; Read-only adversarial checks by Codex &amp;",
                "   Claude + primary-source scan check (IK 2004)",
                "&#x25CB; Infinite Euler products, contour shifts, and",
                "   higher vdC/sieve steps remain in LaTeX only",
                "&#x25CB; NOT yet peer-reviewed by human specialists",
            ],
        ),
        (
            776, 344,
            "#faf5ff", "#9333ea", "#581c87",
            "EXPLICITLY CONDITIONAL",
            "Only 5 Isolated Clauses (Remark 1.1)",
            [
                "1. de la Bret&#x00E8;che (arXiv:2410.02480v2,",
                "   Th&#x00E9;or&#x00E8;me 1.1) &#x2014; ONLY leading (log H)^2",
                "   in Thms 7.2(2), 7.8(2)&#x2013;(3), 7.9(1)",
                "2. Uniform Hardy&#x2013;Littlewood (actual primes)",
                "3. Riemann Hypothesis (O(H^(1/4+&#x03B5;)) bound)",
                "4. Short Kloosterman &amp; 5. Uniform H(q)",
                "All other theorems use published refs only.",
            ],
        ),
    ]

    for bx, bw, bg, border, fg, badge, subtitle, lines in box_specs:
        parts.append(f'<rect x="{bx}" y="{py_row3}" width="{bw}" height="{ph_row3}" rx="10" fill="{bg}" stroke="{border}" stroke-width="1.6"/>')
        parts.append(f'<text x="{bx+14}" y="{py_row3+22}" font-family="{FONT_STACK}" font-size="11.5" font-weight="800" fill="{fg}">{badge}</text>')
        parts.append(f'<text x="{bx+14}" y="{py_row3+40}" font-family="{FONT_STACK}" font-size="13.5" font-weight="700" fill="#0f172a">{subtitle}</text>')
        parts.append(f'<line x1="{bx+14}" y1="{py_row3+48}" x2="{bx+bw-14}" y2="{py_row3+48}" stroke="{border}" stroke-opacity="0.35" stroke-width="1"/>')
        for li, line in enumerate(lines):
            parts.append(f'<text x="{bx+14}" y="{py_row3+65+li*15.5:.1f}" font-family="{FONT_STACK}" font-size="11.0" fill="#1e293b">{line}</text>')

    # Footer
    parts.append(
        f'<text x="40" y="{H-16}" font-family="{FONT_STACK}" font-size="11.5" fill="#64748b">'
        f'Open-research invitation: all LaTeX source, Lean 4 proofs, and C/Python code are public. '
        f'Independent verification, critiques, and GitHub Issues are warmly welcomed.</text>'
    )
    parts.append("</svg>")
    return "\n".join(parts)


def main():
    script_dir = Path(__file__).resolve().parent
    fig_dir = script_dir.parent / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)

    rows = compute_sigma3_and_smooth(max_m=10000)

    f1 = fig_dir / "fig1_modular_rank_inversions.svg"
    f2 = fig_dir / "fig2_sigma3_defect_and_smoothing.svg"
    f3 = fig_dir / "fig3_verification_and_scope_map.svg"

    s1, s2, s3 = build_fig1(), build_fig2(rows), build_fig3()
    for name, svg_str in [(f1.name, s1), (f2.name, s2), (f3.name, s3)]:
        ET.fromstring(svg_str.encode("utf-8"))  # strict XML well-formedness check

    f1.write_text(s1, encoding="utf-8")
    f2.write_text(s2, encoding="utf-8")
    f3.write_text(s3, encoding="utf-8")

    print(f"Generated {f1.name} ({f1.stat().st_size:,} bytes)")
    print(f"Generated {f2.name} ({f2.stat().st_size:,} bytes, {len(rows)} float64 even-h points)")
    print(f"Generated {f3.name} ({f3.stat().st_size:,} bytes)")


if __name__ == "__main__":
    main()
