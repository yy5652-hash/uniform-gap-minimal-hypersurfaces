# Replay the interval certificates

Run the commands below from this directory with Python 3 and a C++17 compiler available as `c++`. The Python drivers use only the standard library. Their default build paths are temporary subdirectories here. Use Python with assertions enabled.

Check the sources, replay transcripts, this README, and the manuscript files
(`../main.tex` and `../main.pdf`) against the supplied SHA-256 list.

```sh
shasum -a 256 -c SHA256SUMS
```

## Baseline certificate for \(0<t\le 3/8\)

```sh
python3 check_gap.py
```

The driver invokes the serial verifier with `3 8 0 3`, corresponding to \(t=3/8\) and \(0\le\tau\le1/3\). The previous version reported 7 min 11 s for its local replay. Expected output follows.

```text
Exact tensor contractions and scalar expansion passed.
COVERED cells=9518711 excluded=4592746 empty=166610 depth=38
```

## Extended certificate for \(3/8\le t\le77/200\)

```sh
python3 check_gap2.py --target 77/200 --jobs 4 --parts 128 --depth 48
```

The driver covers the full domain using 128 closed partitions of the distinguished spectral coordinate on \([0,1]\). The independent local replay on 30 November 2026 took 10 min 20 s with four jobs. Expect the following lines, with the measured runtime replacing `<elapsed>` in the final line. The runtime covers the interval jobs after compilation and rational checks.

```text
EXACT PMD2 spectra=12 weighted_trials=60 offdiagonal=passed
COVERED t=77/200 parts=128/128 cells=9681236 excluded=4734913 empty=105769 depth=31 wall_seconds=<elapsed>
```

To run the extended rational checks by themselves, use `python3 check_gap2.py --checks-only`.

## Uniform certificate at \(T=193/500\)

`check_gap3_uniform.cpp` is the frozen quadratic verifier reconstructed from the
predecessor and the local patch. The archival source is self-contained, and the
driver checks its SHA-256 digest before compilation.

~~~sh
PYTHONDONTWRITEBYTECODE=1 python3 check_gap3.py --uniform-386 \
  --target 193/500 --jobs 3 --parts 128 --depth 44
~~~

Each process is serial. The driver starts each partition on the entire
remaining spectral domain. It checks each tree's leaf identity and records the
128 individual results in order. The node, exclusion, empty and depth totals
are in `uniform-386.log`. Omitting `--uniform-386` selects the higher-degree
experimental verifier.

## Finite-dimensional certificate at \(T=167/400\)

~~~sh
python3 check_gap4.py small  --dims 3 4  --target 167/400 --depth 26
python3 check_gap4.py finite --dims 5 11 --target 167/400 --depth 26
python3 check_gap4.py finite --dims 12 12 --target 167/400 --depth 23 --finite-trace
~~~

The driver compiles `check_gap4.cpp` using `c++ -std=c++17 -O3 -Wall -Wextra`.
To compile once and reuse a local binary, build it with those flags and pass
`--exe ./check-gap4` to the driver. The replay used this option with its
temporary binary and archived `finite-3-11.log` and `finite-12.log`. For
each dimension \(n\), the exact numerical arguments are
`167 400 n n 0 4194304 depth`. The driver sets `PMD4_SMALL=1` for
`small`, `PMD4_FINITE=1` for `finite`, and `PMD4_FINITE_TRACE=1`
when `--finite-trace` is selected. Inherited PMD environment flags are cleared.
Run Python with assertions enabled. For each dimension, the verifier must
return status 0 and emit a `COVERED` summary with
`cells = 2 * (excluded + empty) - 1`. The driver ends a successful request
with `ALL DIMENSIONS COVERED`. The table in the manuscript gives the observed
counts and depths.

The historical search table in the manuscript lists earlier dimension-specific
endpoints and their recorded counts. The full-domain coverage table gives the
common-endpoint results certified by the replay commands above.

## Exact rational checks and controls

~~~sh
python3 check_v2_exact.py
python3 check_gap3.py --diagnostics
python3 check_gap4.py diagnostics
~~~

The saved transcripts are `v2-exact.log`, `pmd3-diagnostics.log` and
`pmd4-diagnostics.log`. The standalone exact check independently enumerates
ordered four-tensor entries and compares the full PMD(4) Gram and projected
witness costs. It also checks the tensor norm, quartic row penalty, interpolation
in \(1/t\), cofactor contractions, weighted row tests and moment identities over
the rationals. The diagnostics check outward enclosures on rational spectra.
The Cartan controls retain the known \(t=1/2\) examples in dimensions 3, 6 and 12.
