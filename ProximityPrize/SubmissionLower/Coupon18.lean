import ProximityPrize.SubmissionLower.Arc119
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace Aster71.Swell
set_option backward.isDefEq.respectTransparency false
open Biv Banner Contact
variable{a b c e h i j l m p q u w L:ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
/-- The lower endpoint varies linearly on this height interval. -/
private theorem lower_line18(hf:953≤h)(hh:h≤1074)(hline:OnLine p q 953 h 1074)
  (hi:i=(131071+953)*b∨132145*b≤ i):
  OnLine p q i (max i ((131071+h)*b)) (max i (132145*b)):=by
 rcases hi with hi|hi
 · rw[hi,max_eq_right (Nat.mul_le_mul_right b (Nat.add_le_add_left hf 131071)),
    max_eq_right (Nat.mul_le_mul_right b (by decide:131071+953≤132145))]
   exact((OnLine.fixed p q 131071).add hline).right b
 have hx:=(Nat.mul_le_mul_right b (show 131071+h≤132145 by omega)).trans hi
 rw[max_eq_left hx,max_eq_left hi]
 exact OnLine.fixed ..
def Block.na2k(b u a w l c i:ℕ)(z:Block):Bool:=
 let m:=z.depth
 let e:=z.scale
 let j:=z.top
 let δ:=z.charge
 decide ((i=(131071+953)*b∨132145*b≤ i)∧132145*b≤j ∧
  e*(j+178295-131071-953)+j+131071*(a-b)≤m*178295) &&
  corner b u a w l m e δ c i 953 &&
  corner b u a w l m e δ c (max i (132145*b)) 1074 &&
  corner b u a w l m e δ c j 953 &&
  corner b u a w l m e δ c j 1074 &&
  meterTest b u a w m e δ
/-- Interpolate both endpoint heights, then interpolate between the two pole degrees. -/
theorem coupon18{z:Block}(ht:a≤l)(hx:z.na2k b u a w l c i=true)
  (hf:953≤h)(hh:h≤1074)(hl:i≤L)(hr:L≤z.top)(hd:(131071+h)*b≤L):
  Biv.allowed (131071+h) L z.depth z.scale ∧
  Funding b u L h l a w z.depth z.scale z.charge c:=by
 rcases z with ⟨m,e,j,δ⟩
 simp only[Block.na2k,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 change L≤j at hr
 have ha {x y:ℕ} (hlo:953≤y) (hhi:y≤1074) (hx:x≤j):
   Biv.allowed (131071+y) x m e:=by
  have hv:=Nat.mul_le_mul_left e (show x+178295-(131071+y)≤j+178295-131071-953 by omega)
  exact⟨by omega,(Nat.add_le_add hv hx).trans ((Nat.le_add_right ..).trans hk)⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178295-(131071+h)≤j+178295-131071-953 by omega)
  unfold limitAt
  omega
 have hV:=hm
 simp only[meterTest,Bool.and_eq_true,decide_eq_true_eq] at hV
 obtain⟨⟨⟨_,_,hA,hR⟩,_⟩,_⟩:=hV
 refine⟨ha hf hh hr,meter_sound hm,hA,hR,ht,hw,?_⟩
 obtain⟨p,q,hp,hq⟩:=weights hf hh
 have hleft:=max_le hl hd
 have hj':=max_le (hl.trans hr) hj
 have hlow:=ha hf hh (hleft.trans hr)
 have htop:=ha hf hh le_rfl
 have hstep:953≤1074:=by decide
 have h₄:=Good.linear hp (lower_line18 hf hh hq hi) hq
  (ha le_rfl hstep (hl.trans hr)) hlow (ha hstep le_rfl hj')
  (corner_sound hA hR h₀) (corner_sound hA hR h₁)
 have h₅:=Good.linear hp (OnLine.fixed p q j) hq
  (ha le_rfl hstep le_rfl) htop (ha hstep le_rfl le_rfl)
  (corner_sound hA hR h₂) (corner_sound hA hR h₃)
 obtain⟨r,s,hrs,hline⟩:=weights hleft hr
 exact Good.linear hrs hline (OnLine.fixed r s h) hlow (ha hf hh hr) htop h₄ h₅
end Aster71.Swell
end
