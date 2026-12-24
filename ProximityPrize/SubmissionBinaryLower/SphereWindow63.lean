import ProximityPrize.SubmissionBinaryLower.Sphere54Tickets
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Sphere51 (level c1 c2 c3 c4 cap)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5300
set_option Elab.async false
/- Combine the short inequality with the node budget before taking
   an upper bound on the Gram diagonal. The long-span alternative
   only occurs in the low exceptional-count range. -/
-- The short branch allows the full span 27000 and two losses of 1281.
def Window63 (H n m v width:ℕ):Prop:=
 (n+m+v≤42000 ∧ width≤29562) ∨
 5*(H+4*(n+m)+width)≤22635115+12*(n+m+v)

theorem window_nodes63 (t n m v r d j i:ℕ)
 (short:1000*t+1310*(2*n+m)≤310710000+1197*v)
 (nodes:12*r+18*d+18*i+11*v+5*j+2097166≤7*t+8*(n+m))
 (hits:j≤d):
 Window63 (t+4194300) n m v (3*(r+d+i)+2*(1281+n+j)):=by
 right
 omega

def Panel63 (z x:ℕ):Prop:=
 (z≤42000 ∧ 1000*x≤4534572000+2690*z) ∨
 5*x≤22635115+12*z

theorem window_panel63 {H n m v span:ℕ} (w:Window63 H n m v span)
 (top:1000*(H+4*(n+m))≤4505010000+2690*(n+m+v)):
 Panel63 (n+m+v) (H+4*(n+m)+span):=by
 rcases w with ⟨lim,cap⟩|h
 ·exact .inl ⟨lim,by omega⟩
 exact .inr h

/- Keep the edge parameter in units of 1/10000 until the Gram estimate.
   All checks below use integer multiplication before coercion to the reals. -/
private def Check64 (N:ℕ) (d m e a b p:ℤ):Prop:=
 0<d∧0≤e∧0≤m∧0≤a∧0≤b∧(N+2:ℤ)*p≤3*d^2∧
 0≤2*a*10000-e∧0≤(a^2+2*b+p)*10000-2*a*e∧
 0≤2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e)∧
 0≤b^2*10000-2*a*b*e+p*((a^2+2*b+p)*10000-2*a*e)∧
 (N:ℤ)*(m*(m^2+a*m+b)^2)*10000<135100000000000000*
   ((2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e))*d^2-N*e*b^2)
private theorem step64 (N:ℕ) (d m e a b p:ℤ) (h:Check64 N d m e a b p):
 level 135100000000000000 d ((e:ℝ)/10000) m a b p N:=by
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩:=h
 unfold level cap c1 c2 c3 c4
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact_mod_cast h0
 ·exact div_nonneg (by exact_mod_cast h1) (by norm_num)
 ·exact_mod_cast h2
 ·exact_mod_cast h3
 ·exact_mod_cast h4
 ·exact_mod_cast h5
 ·have hc:=Int.cast_nonneg (R:=ℝ) h6
  push_cast at hc
  linarith only[hc]
 ·have hc:=Int.cast_nonneg (R:=ℝ) h7
  push_cast at hc
  linarith only[hc]
 ·have hc:=Int.cast_nonneg (R:=ℝ) h8
  push_cast at hc
  linarith only[hc]
 ·have hc:=Int.cast_nonneg (R:=ℝ) h9
  push_cast at hc
  linarith only[hc]
 ·have hc:=(Int.cast_lt (R:=ℝ)).mpr h10
  push_cast at hc
  norm_num
  linarith only[hc]

theorem panel63 {z x y:ℕ} (r:Panel63 z x)
 (high:z≤64077) (cnt:y+z≤2097152):
 ∃ (N:ℕ),y≤N ∧
  ∃ (l m e:ℤ) (h k p:ℝ),m≤725000∧(510:ℤ)≤516∧2*l+z≤871000 ∧
   (x:ℤ)+510≤m+2*1479061+1048575 ∧
   510*10000≤e+7*(z:ℤ) ∧
   Sphere51.level 135100000000000000 l ((e:ℝ)/10000) m h k p N:=by
 have first:1000*x≤4534572000+2690*z:=by unfold Panel63 at r;omega
 by_cases h3011:z≤3011
 ·refine ⟨2097152,by omega,433994,536484,5100000,532,3847,269437,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2097152 433994 536484 5100000 532 3847 269437:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h6022:z≤6022
 ·refine ⟨2094140,by omega,432489,544584,5078916,532,3847,267957,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2094140 432489 544584 5078916 532 3847 267957:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h9064:z≤9064
 ·refine ⟨2091129,by omega,430968,552767,5057839,532,4571,266458,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2091129 430968 552767 5057839 532 4571 266458:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h12106:z≤12106
 ·refine ⟨2088087,by omega,429447,560950,5036545,532,4571,264966,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2088087 429447 560950 5036545 532 4571 264966:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h15064:z≤15064
 ·refine ⟨2085045,by omega,427968,568907,5015251,533,5475,263528,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2085045 427968 568907 5015251 533 5475 263528:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h18022:z≤18022
 ·refine ⟨2082087,by omega,426489,576864,4994545,533,5475,262082,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2082087 426489 576864 4994545 533 5475 262082:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h20791:z≤20791
 ·refine ⟨2079129,by omega,425104,584312,4973839,533,6183,260753,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2079129 425104 584312 4973839 533 6183 260753:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h23560:z≤23560
 ·refine ⟨2076360,by omega,423720,591761,4954456,533,6183,259403,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2076360 423720 591761 4954456 533 6183 259403:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h26059:z≤26059
 ·refine ⟨2073591,by omega,422470,598483,4935073,535,7194,258219,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2073591 422470 598483 4935073 535 7194 258219:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h28558:z≤28558
 ·refine ⟨2071092,by omega,421221,605206,4917580,535,7194,257004,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2071092 421221 605206 4917580 535 7194 257004:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h30739:z≤30739
 ·refine ⟨2068593,by omega,420130,611072,4900087,536,7967,255984,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2068593 420130 611072 4900087 536 7967 255984:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h32920:z≤32920
 ·refine ⟨2066412,by omega,419040,616939,4884820,536,7967,254926,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2066412 419040 616939 4884820 536 7967 254926:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h34768:z≤34768
 ·refine ⟨2064231,by omega,418116,621910,4869553,537,8665,254071,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2064231 418116 621910 4869553 537 8665 254071:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h36616:z≤36616
 ·refine ⟨2062383,by omega,417192,626882,4856617,537,8665,253176,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2062383 417192 626882 4856617 537 8665 253176:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h38144:z≤38144
 ·refine ⟨2060535,by omega,416428,630992,4843681,539,9457,252476,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2060535 416428 630992 4843681 539 9457 252476:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h39672:z≤39672
 ·refine ⟨2059007,by omega,415664,635102,4832985,539,9457,251737,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2059007 415664 635102 4832985 539 9457 251737:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h40836:z≤40836
 ·refine ⟨2057479,by omega,415082,638233,4822289,540,10004,251219,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2057479 415082 638233 4822289 540 10004 251219:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h42000:z≤42000
 ·refine ⟨2056315,by omega,414500,641365,4814141,540,10004,250657,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2056315 414500 641365 4814141 540 10004 250657:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 have highCost:5*x≤22635115+12*z:=by unfold Panel63 at r;omega
 by_cases h46678:z≤46678
 ·refine ⟨2055151,by omega,412161,632863,4805993,536,9528,247976,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2055151 412161 632863 4805993 536 9528 247976:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h50569:z≤50569
 ·refine ⟨2050473,by omega,410215,642201,4773247,537,10260,246201,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2050473 410215 642201 4773247 537 10260 246201:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h53730:z≤53730
 ·refine ⟨2046582,by omega,408635,649788,4746010,539,11071,244772,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2046582 408635 649788 4746010 539 11071 244772:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h56250:z≤56250
 ·refine ⟨2043421,by omega,407375,655836,4723883,541,11796,243641,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2043421 407375 655836 4723883 541 11796 243641:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h58229:z≤58229
 ·refine ⟨2040901,by omega,406385,660585,4706243,542,12272,242758,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2040901 406385 660585 4706243 542 12272 242758:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h59766:z≤59766
 ·refine ⟨2038922,by omega,405617,664274,4692390,543,12684,242076,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2038922 405617 664274 4692390 543 12684 242076:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h60948:z≤60948
 ·refine ⟨2037385,by omega,405026,667111,4681631,544,13043,241553,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2037385 405026 667111 4681631 544 13043 241553:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h61850:z≤61850
 ·refine ⟨2036203,by omega,404575,669276,4673357,544,13187,241155,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2036203 404575 669276 4673357 544 13187 241155:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h62536:z≤62536
 ·refine ⟨2035301,by omega,404232,670922,4667043,545,13469,240853,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2035301 404232 670922 4667043 545 13469 240853:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h63056:z≤63056
 ·refine ⟨2034615,by omega,403972,672170,4662241,545,13552,240625,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2034615 403972 672170 4662241 545 13552 240625:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h63448:z≤63448
 ·refine ⟨2034095,by omega,403776,673111,4658601,546,13788,240453,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2034095 403776 673111 4658601 546 13788 240453:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h63744:z≤63744
 ·refine ⟨2033703,by omega,403628,673821,4655857,546,13836,240323,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2033703 403628 673821 4655857 546 13836 240323:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h63966:z≤63966
 ·refine ⟨2033407,by omega,403517,674354,4653785,546,13872,240226,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2033407 403517 674354 4653785 546 13872 240226:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 refine ⟨2033185,by omega,403461,674620,4652231,546,13901,240185,by decide,by decide,by omega,by omega,by omega,?_⟩
 have chk:Check64 2033185 403461 674620 4652231 546 13901 240185:=by unfold Check64;decide +kernel
 exact_mod_cast step64 _ _ _ _ _ _ _ chk
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
