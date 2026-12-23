#!/usr/bin/env bash
# cmp every HexCoverings C file of the tree against c-beb, after renaming the two auto-named
# instance symbols in the c-beb copy to their explicit names.
S=/var/tmp/w22a-cov6-scratch; T=/var/tmp/w22a-cov6/.lake/build/ir
out=$S/ccheck; mkdir -p $out
for f in $(ls $S/c-beb); do
  if [ "$f" = HexCoverings.c ]; then h=$T/HexCoverings.c; else h=$T/HexCoverings/$f; fi
  sed -e 's/instHashableMono__hexCoverings/instHashableMono/g' -e 's/instInhabitedDensePolyRat__hexCoverings/instInhabitedDensePolyRat/g' $S/c-beb/$f > $out/$f
  if cmp -s $S/c-beb/$f $h; then echo "identical          $f"
  elif cmp -s $out/$f $h; then echo "identical-renamed  $f ($(grep -c 'instHashableMono__hexCoverings\|instInhabitedDensePolyRat__hexCoverings' $S/c-beb/$f) lines renamed)"
  else echo "DIFFERENT          $f"; fi
done
