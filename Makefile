PY := python3 -IB
.NOTPARALLEL:
.PHONY: complete check verify candidates
complete: verify candidates

check:
	sha256sum --quiet --check SHA256SUMS
ifneq ($(wildcard verification/results/manifest17.sha256),)
	cd verification && sha256sum --quiet --check results/manifest17.sha256
endif
	$(PY) replication/run.py setup

verify: check
	$(PY) replication/run.py verify

candidates: check
ifneq ($(wildcard manuscript/states.tex),)
	$(PY) replication/table.py
	$(PY) replication/run.py paper states
	$(PY) replication/run.py paper states-online
endif
ifneq ($(wildcard manuscript/distribution.tex),)
	$(PY) replication/run.py paper distribution
	$(PY) replication/run.py paper distribution-online
endif
