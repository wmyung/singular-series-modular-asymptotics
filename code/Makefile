CC ?= cc
CFLAGS_STRICT = -O3 -Wall -Wextra -Wconversion -Werror -pthread
CFLAGS_BASE = -O3 -Wall -Wextra -pthread
LDFLAGS = -lm -pthread

TARGETS = verify_sigma3_theorem explore_sigma4_and_extremal verify_sigma5_theorem verify_scale_extension probe_d2_exact

.PHONY: all clean certify

all: $(TARGETS)

verify_sigma3_theorem: verify_sigma3_theorem.c
	$(CC) $(CFLAGS_BASE) $< -o $@ $(LDFLAGS)

explore_sigma4_and_extremal: explore_sigma4_and_extremal.c
	$(CC) $(CFLAGS_BASE) $< -o $@ $(LDFLAGS)

verify_sigma5_theorem: verify_sigma5_theorem.c
	$(CC) $(CFLAGS_STRICT) $< -o $@ $(LDFLAGS)

verify_scale_extension: verify_scale_extension.c
	$(CC) $(CFLAGS_BASE) $< -o $@ $(LDFLAGS)

probe_d2_exact: probe_d2_exact.c
	$(CC) $(CFLAGS_STRICT) $< -o $@ $(LDFLAGS)

certify:
	python3 certify_corollary23.py

clean:
	rm -f $(TARGETS)
