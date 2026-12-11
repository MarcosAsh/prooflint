# Mizar

Mizar is compared through its own tools. `provers/mizar/xlint-mizar ARTICLE.miz...` runs relprem,
relinfer, reliters, trivdemo, chklab and inacc (printed as `unused`) and irrths and irrvoc
(`unused_imports`) on a copy of each article. It needs `MIZFILES` and the Mizar programs on `PATH`;
Mizar 8.1.15 unpacks from its i386 tarball into `~/opt/mizar` without root. On `xboole_1` of MML
5.106.1517 (116 theorems, 406 steps) the tools report 25 irrelevant inferences and one reference
that can move, in 1.6 s.
