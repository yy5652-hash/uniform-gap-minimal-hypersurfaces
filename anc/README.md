# Replay the interval certificates

Run the commands below from this directory with Python 3 and a C++17 compiler available as `c++`. Both drivers use only the Python standard library, run exact rational checks, and compile the C++ source in a temporary directory. Use Python with assertions enabled.

Check the four source files against the supplied SHA-256 list.

```sh
shasum -a 256 -c SHA256SUMS
```

## Baseline certificate for \(0<t\le 3/8\)

```sh
python3 check_gap.py
```

The driver invokes the serial verifier with `3 8 0 3`, corresponding to \(t=3/8\) and \(0\le\tau\le1/3\). The local replay took 7 min 11 s. Expected output follows.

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
