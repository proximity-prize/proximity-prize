import ProximityPrize.SubmissionBinaryLower.Sphere54Tickets
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Sphere51 (level c1 c2 c3 c4 cap)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5300
set_option Elab.async false
/- Combine the short inequality with the node budget before taking
   an upper bound on the Gram diagonal. The long-span alternative
   only occurs in the low exceptional-count range. -/
-- The short branch allows the full span 29100 and two losses of 1361.
def Window63 (H n m v width:ℕ):Prop:=
 (n+m+v≤36750 ∧ width≤31822) ∨
 5*(H+4*(n+m)+width)≤22644825+12*(n+m+v)

theorem window_nodes63 (t n m v r d j i:ℕ)
 (short:1000*t+1310*(2*n+m)≤311357926+1197*v)
 (nodes:12*r+18*d+18*i+11*v+5*j+2097166≤7*t+8*(n+m))
 (hits:j≤d):
 Window63 (t+4194300) n m v (3*(r+d+i)+2*(1361+n+j)):=by
 right
 omega

def Panel63 (z x:ℕ):Prop:=
 (z≤36750 ∧ 1000*x≤4537480000+2690*z) ∨
 5*x≤22644825+12*z

theorem window_panel63 {H n m v span:ℕ} (w:Window63 H n m v span)
 (top:1000*(H+4*(n+m))≤4505658000+2690*(n+m+v)):
 Panel63 (n+m+v) (H+4*(n+m)+span):=by
 rcases w with w|w
 ·left;omega
 exact Or.inr w

/- Keep the edge parameter in units of 1/10000 until the Gram estimate.
   All checks below use integer multiplication before coercion to the reals. -/
private def Check64 (N:ℕ) (d m e a b p:ℤ):Prop:=
 0<d∧0≤e∧0≤m∧0≤a∧0≤b∧(N+2:ℤ)*p≤3*d^2∧
 0≤2*a*10000-e∧0≤(a^2+2*b+p)*10000-2*a*e∧
 0≤2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e)∧
 0≤b^2*10000-2*a*b*e+p*((a^2+2*b+p)*10000-2*a*e)∧
 (N:ℤ)*(m*(m^2+a*m+b)^2)*10000<162100000000000000*
   ((2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e))*d^2-N*e*b^2)
private theorem step64 (N:ℕ) (d m e a b p:ℤ) (h:Check64 N d m e a b p):
 level 162100000000000000 d ((e:ℝ)/10000) m a b p N:=by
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
 (high:z≤68768) (cnt:y+z≤2097152):
 ∃ (N:ℕ),y≤N ∧
  ∃ (l m e:ℤ) (h k p:ℝ),m≤725000∧(510:ℤ)≤516∧2*l+z≤871000 ∧
   (x:ℤ)+510≤m+2*1479061+1048575 ∧
   510*10000≤e+7*(z:ℤ) ∧
   Sphere51.level 162100000000000000 l ((e:ℝ)/10000) m h k p N:=by
 rcases r with ⟨hl,hr⟩|r
 ·clear high
  by_cases h7328:z≤7328
  ·refine ⟨2097152,by omega,431836,551006,5100000,530,3487,266764,by decide,by decide,by omega,by omega,by omega,?_⟩
   have chk:Check64 2097152 431836 551006 5100000 530 3487 266764:=by unfold Check64;decide +kernel
   exact_mod_cast step64 _ _ _ _ _ _ _ chk
  by_cases h14928:z≤14928
  ·refine ⟨2089823,by omega,428036,571450,5048697,529,4190,263009,by decide,by decide,by omega,by omega,by omega,?_⟩
   have chk:Check64 2089823 428036 571450 5048697 529 4190 263009:=by unfold Check64;decide +kernel
   exact_mod_cast step64 _ _ _ _ _ _ _ chk
  by_cases h22462:z≤22462
  ·refine ⟨2082223,by omega,424269,591716,4995497,530,5269,259343,by decide,by decide,by omega,by omega,by omega,?_⟩
   have chk:Check64 2082223 424269 591716 4995497 530 5269 259343:=by unfold Check64;decide +kernel
   exact_mod_cast step64 _ _ _ _ _ _ _ chk
  by_cases h29592:z≤29592
  ·refine ⟨2074689,by omega,420704,610896,4942759,530,6166,255929,by decide,by decide,by omega,by omega,by omega,?_⟩
   have chk:Check64 2074689 420704 610896 4942759 530 6166 255929:=by unfold Check64;decide +kernel
   exact_mod_cast step64 _ _ _ _ _ _ _ chk
  by_cases h36042:z≤36042
  ·refine ⟨2067559,by omega,417479,628246,4892849,532,7359,252890,by decide,by decide,by omega,by omega,by omega,?_⟩
   have chk:Check64 2067559 417479 628246 4892849 532 7359 252890:=by unfold Check64;decide +kernel
   exact_mod_cast step64 _ _ _ _ _ _ _ chk
  refine ⟨2061109,by omega,417125,630151,4847699,543,10140,253251,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2061109 417125 630151 4847699 543 10140 253251:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h8114:z≤8114
 ·refine ⟨2097152,by omega,431443,542252,5100000,528,3133,266279,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2097152 431443 542252 5100000 528 3133 266279:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h16826:z≤16826
 ·refine ⟨2089037,by omega,427087,563161,5043195,527,3927,261943,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2089037 427087 563161 5043195 527 3927 261943:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h25774:z≤25774
 ·refine ⟨2080325,by omega,422613,584636,4982211,527,4959,257558,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2080325 422613 584636 4982211 527 4959 257558:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h34536:z≤34536
 ·refine ⟨2071377,by omega,418232,605665,4919575,527,6015,253335,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2071377 418232 605665 4919575 527 6015 253335:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h42708:z≤42708
 ·refine ⟨2062615,by omega,414146,625278,4858241,528,7219,249464,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2062615 414146 625278 4858241 528 7219 249464:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h49982:z≤49982
 ·refine ⟨2054443,by omega,410509,642735,4801037,530,8525,246077,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2054443 410509 642735 4801037 530 8525 246077:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h56190:z≤56190
 ·refine ⟨2047169,by omega,407405,657634,4750119,533,9898,243231,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2047169 407405 657634 4750119 533 9898 243231:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h61302:z≤61302
 ·refine ⟨2040961,by omega,404849,669903,4706663,535,10977,240919,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2040961 404849 669903 4706663 535 10977 240919:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h65388:z≤65388
 ·refine ⟨2035849,by omega,402806,679710,4670879,538,12100,239093,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2035849 402806 679710 4670879 538 12100 239093:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 by_cases h68580:z≤68580
 ·refine ⟨2031763,by omega,401210,687370,4642277,540,12932,237679,by decide,by decide,by omega,by omega,by omega,?_⟩
  have chk:Check64 2031763 401210 687370 4642277 540 12932 237679:=by unfold Check64;decide +kernel
  exact_mod_cast step64 _ _ _ _ _ _ _ chk
 refine ⟨2028571,by omega,401116,687822,4619933,546,14422,237941,by decide,by decide,by omega,by omega,by omega,?_⟩
 have chk:Check64 2028571 401116 687822 4619933 546 14422 237941:=by unfold Check64;decide +kernel
 exact_mod_cast step64 _ _ _ _ _ _ _ chk
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
