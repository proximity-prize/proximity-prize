import ProximityPrize.SubmissionBinaryLower.Sphere54Tickets
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Sphere51 (level c1 c2 c3 c4 cap)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5300
set_option Elab.async false
/- Combine the short inequality with the node budget before taking
   an upper bound on the Gram diagonal. The long-span alternative
   only occurs in the low exceptional-count range. -/
def Window63 (H n m v width:ℕ):Prop:=
 (n+m+v≤42000 ∧ width≤29402) ∨
 5*(H+4*(n+m)+width)≤22627500+12*(n+m+v)

theorem window_nodes63 (t n m v r d j i:ℕ)
 (short:1000*t+1310*(2*n+m)≤310169000+1197*v)
 (nodes:12*r+18*d+18*i+11*v+5*j+2097166≤7*t+8*(n+m))
 (hits:j≤d):
 Window63 (t+4194300) n m v (3*(r+d+i)+2*(1201+n+j)):=by
 right
 omega

def Panel63 (z x:ℕ):Prop:=
 (z≤42000 ∧ 1000*x≤4534402000+2690*z) ∨
 5*x≤22627500+12*z

theorem window_panel63 {H n m v span:ℕ} (w:Window63 H n m v span)
 (top:1000*(H+4*(n+m))≤4505000000+2690*(n+m+v)):
 Panel63 (n+m+v) (H+4*(n+m)+span):=by
 rcases w with ⟨lim,cap⟩|h
 ·exact .inl ⟨lim,by omega⟩
 exact .inr h

private def Check63 (N:ℕ) (d m e a b p:ℤ):Prop:=
 0<d∧0≤e∧0≤m∧0≤a∧0≤b∧(N+2:ℤ)*p≤3*d^2∧
 0≤2*a-e∧0≤a^2+2*b-2*a*e+p∧
 0≤2*a*b-e*(a^2+2*b)+p*(2*a-e)∧
 0≤b^2-2*a*b*e+p*(a^2+2*b-2*a*e+p)∧
 (N:ℤ)*(m*(m^2+a*m+b)^2)<135100000000000000*((2*a*b-e*(a^2+2*b)+p*(2*a-e))*d^2-N*e*b^2)
private theorem step63 (N:ℕ) (d m e a b p:ℤ) (h:Check63 N d m e a b p):
 level 135100000000000000 d e m a b p N:=by
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩:=h
 unfold level cap c1 c2 c3 c4
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact_mod_cast h0
 ·exact_mod_cast h1
 ·exact_mod_cast h2
 ·exact_mod_cast h3
 ·exact_mod_cast h4
 ·exact_mod_cast h5
 ·exact_mod_cast h6
 ·exact_mod_cast h7
 ·exact_mod_cast h8
 ·exact_mod_cast h9
 ·exact_mod_cast h10

theorem panel63 {z x y:ℕ} (r:Panel63 z x)
 (high:z≤61483) (cnt:y+z≤2097152):
 ∃ (N:ℕ),y≤N ∧
  ∃ (l m e:ℤ) (h k p:ℝ),m≤725000∧(510:ℤ)≤516∧2*l+z≤871000 ∧
   (x:ℤ)+510≤m+2*1479061+1048575 ∧
   510*10000≤e*10000+7*(z:ℤ) ∧
   Sphere51.level 135100000000000000 l e m h k p N:=by
 have first:1000*x≤4534402000+2690*z:=by unfold Panel63 at r;omega
 by_cases h6022:z≤6022
 ·refine ⟨2097152,by omega,432489,544414,510,532,3847,267572,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check63 2097152 432489 544414 510 532 3847 267572:=by unfold Check63;decide +kernel
  exact_mod_cast step63 _ _ _ _ _ _ _ chk
 by_cases h11850:z≤11850
 ·refine ⟨2091129,by omega,429575,560091,506,532,4534,264739,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check63 2091129 429575 560091 506 532 4534 264739:=by unfold Check63;decide +kernel
  exact_mod_cast step63 _ _ _ _ _ _ _ chk
 by_cases h17439:z≤17439
 ·refine ⟨2085301,by omega,426780,575125,502,533,5394,262035,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check63 2085301 426780 575125 502 533 5394 262035:=by unfold Check63;decide +kernel
  exact_mod_cast step63 _ _ _ _ _ _ _ chk
 by_cases h22794:z≤22794
 ·refine ⟨2079712,by omega,424103,589530,498,533,6078,259453,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check63 2079712 424103 589530 498 533 6078 259453:=by unfold Check63;decide +kernel
  exact_mod_cast step63 _ _ _ _ _ _ _ chk
 by_cases h26852:z≤26852
 ·refine ⟨2074357,by omega,422074,600446,495,534,6766,257640,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check63 2074357 422074 600446 495 534 6766 257640:=by unfold Check63;decide +kernel
  exact_mod_cast step63 _ _ _ _ _ _ _ chk
 by_cases h30616:z≤30616
 ·refine ⟨2070299,by omega,420192,610572,492,535,7454,255848,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check63 2070299 420192 610572 492 535 7454 255848:=by unfold Check63;decide +kernel
  exact_mod_cast step63 _ _ _ _ _ _ _ chk
 by_cases h34238:z≤34238
 ·refine ⟨2066535,by omega,418381,620315,489,536,8141,254110,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check63 2066535 418381 620315 489 536 8141 254110:=by unfold Check63;decide +kernel
  exact_mod_cast step63 _ _ _ _ _ _ _ chk
 by_cases h36752:z≤36752
 ·refine ⟨2062913,by omega,417124,627077,487,537,8659,253028,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check63 2062913 417124 627077 487 537 8659 253028:=by unfold Check63;decide +kernel
  exact_mod_cast step63 _ _ _ _ _ _ _ chk
 by_cases h39073:z≤39073
 ·refine ⟨2060399,by omega,415963,633321,485,539,9350,251929,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check63 2060399 415963 633321 485 539 9350 251929:=by unfold Check63;decide +kernel
  exact_mod_cast step63 _ _ _ _ _ _ _ chk
 by_cases h41328:z≤41328
 ·refine ⟨2058078,by omega,414836,639387,483,540,9868,250848,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check63 2058078 414836 639387 483 540 9868 250848:=by unfold Check63;decide +kernel
  exact_mod_cast step63 _ _ _ _ _ _ _ chk
 by_cases h42000:z≤42000
 ·refine ⟨2055823,by omega,414500,641195,482,542,10403,250717,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check63 2055823 414500 641195 482 542 10403 250717:=by unfold Check63;decide +kernel
  exact_mod_cast step63 _ _ _ _ _ _ _ chk
 have highCost:5*x≤22627500+12*z:=by unfold Panel63 at r;omega
 by_cases h46472:z≤46472
 ·refine ⟨2055151,by omega,412264,630845,481,535,9284,248100,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check63 2055151 412264 630845 481 535 9284 248100:=by unfold Check63;decide +kernel
  exact_mod_cast step63 _ _ _ _ _ _ _ chk
 by_cases h50082:z≤50082
 ·refine ⟨2050679,by omega,410459,639509,478,537,10141,246469,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check63 2050679 410459 639509 478 537 10141 246469:=by unfold Check63;decide +kernel
  exact_mod_cast step63 _ _ _ _ _ _ _ chk
 by_cases h53492:z≤53492
 ·refine ⟨2047069,by omega,408754,647693,475,538,10825,244856,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check63 2047069 408754 647693 475 538 10825 244856:=by unfold Check63;decide +kernel
  exact_mod_cast step63 _ _ _ _ _ _ _ chk
 by_cases h55856:z≤55856
 ·refine ⟨2043659,by omega,407572,653367,473,540,11514,243849,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check63 2043659 407572 653367 473 540 11514 243849:=by unfold Check63;decide +kernel
  exact_mod_cast step63 _ _ _ _ _ _ _ chk
 by_cases h58046:z≤58046
 ·refine ⟨2041295,by omega,406477,658623,471,541,12029,242821,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check63 2041295 406477 658623 471 541 12029 242821:=by unfold Check63;decide +kernel
  exact_mod_cast step63 _ _ _ _ _ _ _ chk
 by_cases h59261:z≤59261
 ·refine ⟨2039105,by omega,405869,661539,470,542,12376,242355,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check63 2039105 405869 661539 470 542 12376 242355:=by unfold Check63;decide +kernel
  exact_mod_cast step63 _ _ _ _ _ _ _ chk
 by_cases h60340:z≤60340
 ·refine ⟨2037890,by omega,405330,664129,469,543,12720,241856,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check63 2037890 405330 664129 469 543 12720 241856:=by unfold Check63;decide +kernel
  exact_mod_cast step63 _ _ _ _ _ _ _ chk
 by_cases h61394:z≤61394
 ·refine ⟨2036811,by omega,404803,666658,468,543,12893,241355,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check63 2036811 404803 666658 468 543 12893 241355:=by unfold Check63;decide +kernel
  exact_mod_cast step63 _ _ _ _ _ _ _ chk
 refine ⟨2035757,by omega,404758,666872,468,544,13069,241426,by decide,by decide,by omega,by omega,by omega,?_⟩
 have chk:Check63 2035757 404758 666872 468 544 13069 241426:=by unfold Check63;decide +kernel
 exact_mod_cast step63 _ _ _ _ _ _ _ chk
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
