import PathTSP

set_option pp.universes false
set_option pp.proofs false
open PathTSP
#print PathTSP.HK
#print PathTSP.Distances
#print PathTSP.Hamilton
#print PathTSP.lengthOf
#print PathTSP.cost
#print PathTSP.PairE
#print PathTSP.Minimum
#print PathTSP.ratios
#print PathTSP.allRatios
#print PathTSP.rationalRatios
#print PathTSP.Alg.bits
#print PathTSP.Alg.inputLength
#print PathTSP.Exact.program
#print PathTSP.Alg.Result
#check @PathTSP.HK.three_halves
#check @PathTSP.Cycles.simple_cover
#check @PathTSP.two_cut
#check @PathTSP.all_optima
#check @PathTSP.gap_sSup
#check @PathTSP.rational_family
#check @PathTSP.Exact.refinement
#check @PathTSP.Exact.uniform
#check @PathTSP.Exact.zero_case
#check @PathTSP.Exact.optimal_factor
#check @PathTSP.verified
