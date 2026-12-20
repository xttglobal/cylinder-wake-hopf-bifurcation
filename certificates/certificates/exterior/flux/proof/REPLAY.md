Run in `certificates/exterior/flux`. Use one thread and binary64 with gradual underflow.
Obtain the two arrays by the published replay procedure. The chart record includes both hashes.

Timing a single two-row witness without the six following radii gives `proof/timing.txt`.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 ORDER=5 EXP_PART=0 PYTHONDONTWRITEBYTECODE=1
python3 chart_flow.py sup proof/timing-sup.npz >proof/chart-sup.txt
g++ -O3 -std=c++17 -ffp-contract=off -mavx2 -mno-fma -DWAKE -fPIC -shared -o proof/timing.so rotated.cpp
python3 checked_charts.py 0 proof/timing-sup.npz ./proof/timing.so timing >proof/timing.txt
```

The full witnesses have indices 0 through 136 inclusive, one invocation of
`bash chart-verified.sh INDEX` per index. Start with 0 (full kernel) and
115 (exponential part) for timing. The final `END OK` for each of the two
charts at indices 115 through 136 is also followed by `BOTH OK`.

For the jet tube, the incident sources and the power tests use

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
c=../../oscillation/runs/base_spline.npz
python3 -B jet_tube.py "$c" jet.npz check 5 >proof/jet-timing.txt
python3 -B jet_tube.py "$c" jet.npz check >proof/jet.txt
g++ -O3 -std=c++17 -DWAKE -ffp-contract=off -mavx2 -mno-fma -fPIC -shared -o proof/libharm.so harmonic.cpp
python3 -B harmonic_run.py proof/timing-sup.npz ./proof/libharm.so 11 4 >proof/harmonic-timing.txt
bash proof/harmonic.sh
```

The first four prices were timed before adding a check of the componentwise
comparison with the integer prices. The complete run requires this comparison.

The two covers use `bash proof/incident.sh 1` for the first shell timing,
`bash proof/incident.sh` and `bash proof/off.sh` for the complete incident
and off-axis records. The latter leaves `proof/density.bin` for use below.

Run the wall and collar checks after the off-axis calculation.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B wall_disc.py >proof/wall.txt
g++ -std=c++17 -O3 -ffp-contract=off -mno-fma collar.cpp -o proof/collar
proof/collar proof/density.bin 2 0 .0009765625 0 6.5 >proof/collar-time.txt
bash proof/collar.sh
python3 -B verify_flux.py >proof/links.txt
```

This last step requires the three identical source tables in
`../../linear/runs/`. The binary files generated in these runs are scratch.
The logged hashes in the source and off-axis calculations bind the inputs
and the regenerated binaries to one another.

For the four starting circles use workers 115 to 136 and the records above.

```sh
python3 -B gather_charts.py circles >proof/gather-circles.txt
sh compare.sh a proof/density.bin proof/circles_a.txt proof/cmp proof/cmp/transport proof/cmp/barrier proof/cmp/caps proof/cmp/small >proof/compare_a.log 2>&1
python3 -B finish_flux.py circles >proof/finish-circles.txt
```

The assembled orbit and cross logs, scratch executables and temporary
cap and control tables can all be regenerated from these commands.

For the central rectangles, use workers 0 through 114. Rebuild the four
intermediate logs in the order checked by the price-table reader, run
both continuous-domain comparisons and check the union of all regions.

```sh
python3 -B gather_charts.py central >proof/gather-central.txt
sh central.sh a proof/inside_a.log proof/side_a.log proof/across_a.log proof/anchor_a.log proof/prices_a.txt proof/long_a.txt proof/interpolate proof/integrate >proof/central_a.log 2>&1
python3 -B finish_flux.py >proof/finish.txt
```

The six merged logs contain only concatenations of the archived worker
outputs. The two `gather_charts.py` commands reconstruct them. The full
replay checks the actual density, the recorded inputs and every price
table. For the short record replay the comparison density checksum must
agree with the unique one in `proof/off-27.txt`.
