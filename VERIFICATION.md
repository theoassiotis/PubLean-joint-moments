# Verification

Use the pinned Lean toolchain and Python 3.11 or newer.

```sh
python3 -B verification/check.py
bash scripts/verify.sh
```

The Python command checks the source inventory, contracts, dependencies, hashes and links. The shell command additionally builds the ordinary library and elaborates `verification/Check.lean` to consume the expanded statements and report transitive axioms.

```sh
bash scripts/verify-comparator.sh --native /path/to/new-results
```

Native Comparator requires working Bubblewrap. The offline container export arrangement is also available on Linux with rootless Docker.

```sh
docker build -t joint-moments-check - < comparators/Dockerfile
bash scripts/verify-comparator.sh --docker-export joint-moments-check /path/to/new-results
```

Use a new output directory. Set `COMPARATOR_CONTAINER_USER` if your Docker UID mapping requires it. In the export arrangement, the judge uses the documented supplied-export mode inside an offline container. Its inner Bubblewrap flag is disabled and the outer container supplies isolation.

[Recorded checks](VERIFICATION_REPORT.md) · [Statements](verification/statements.json)
