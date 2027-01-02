import ProximityPrize.SubmissionLower.Arc053
import ProximityPrize.SubmissionLower.Slateord5_16
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
section
section Arc177
/- AsterSprigSolve12 -/
section
/-! Lift the fourth-order contact equation after rescaling the linear coefficient. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{P₃ P₄:ahI k}
theorem a5A(hf:constantCoeff F=0)(hg:constantCoeff G=1)
  (hF:Slope g (-L) F)(hG:Slope g 0 G)(hH:Slope g L H)(hZ:Slope g (L+L) P₃)
  (hW:Slope g (L+L+L) P₄)(n:ℕ):
  ∃Q:ahI k,constantCoeff Q=0∧Slope g (-L) Q∧aLr (n+1) (F+G*Q+H*Q^2+P₃*Q^3+P₄*Q^4):=by
 induction n with
 | zero=>
  refine⟨0,map_zero _,Slope.zero _ _,aLG.mpr ?_⟩
  simp[hf]
 | succ n ih=>
  obtain⟨Q,hq,hQ,h⟩:=ih
  let V:=F+G*Q+H*Q^2+P₃*Q^3+P₄*Q^4
  have hv:constantCoeff V=0:=h.cc (Nat.succ_pos _)
  have hVs:Slope g (-L) V:=by
   refine((hF.aL6 hG hH hQ).add ?_).add ?_
   · rw[show P₃*Q^3=P₃*Q*Q*Q by ring]
     exact(((hZ.mul hQ).mul hQ).mul hQ).mono (by omega)
   rw[show P₄*Q^4=P₄*Q*Q*Q*Q by ring]
   exact((((hW.mul hQ).mul hQ).mul hQ).mul hQ).mono (by omega)
  refine⟨Q-V,by rw[map_sub,hq,hv,sub_zero],hQ.sub hVs,?_⟩
  have hx:aLr 1 (1-G-2*H*Q+H*V-P₃*(3*Q^2-3*Q*V+V^2)-P₄*(4*Q^3-6*Q^2*V+4*Q*V^2-V^3)):=by
   rw[aLG]
   simp[hq,hg,hv]
  have he:F+G*(Q-V)+H*(Q-V)^2+P₃*(Q-V)^3+P₄*(Q-V)^4 =
    V*(1-G-2*H*Q+H*V-P₃*(3*Q^2-3*Q*V+V^2)-P₄*(4*Q^3-6*Q^2*V+4*Q*V^2-V^3)):=by unfold V;ring
  rw[he]
  exact h.mul hx
theorem a5I(hF:Slope g ((δ:ℤ)-γ) F)(hf:constantCoeff F=0)
  (hG:Slope g δ G)(hH:Slope g ((γ:ℤ)+δ) H)
  (hZ:Slope g ((γ:ℤ)+γ+δ) P₃)(hW:Slope g ((γ:ℤ)+γ+γ+δ) P₄)
  (hA:A=constantCoeff G)(n:ℕ):
  ∃Q:ahI k,constantCoeff Q=0∧Slope (g+2*δ) (-(γ:ℤ)) Q ∧
   aLr (n+1) (aLJ (A^2) F+aLJ (A^2) G*Q+aLJ (A^2) H*Q^2+aLJ (A^2) P₃*Q^3+aLJ (A^2) P₄*Q^4):=by
 have ha:A.natDegree≤δ:=hA.symm ▸ aL2 hG
 let L':ℤ:=γ+δ
 let U:=aMd A 2 2 F
 have hu:constantCoeff U=0:=(aMg ..).trans hf
 have hU:Slope (g+2*δ) (-L') U:=by
  have hx:=aMh ha hF (le_rfl:2≤2) (Or.inr hf)
  apply hx.mono
  unfold L'
  push_cast
  linarith
 obtain⟨V,hv,hV,hy⟩:=aL1 hG (show 1≤2 by decide)
 rw[←hA] at hy
 have hz:=aMi.mpr (aJd.const ha (g+2*δ))
 have hZ':Slope (g+2*δ) (L'+L') (cc A*aLJ (A^2) P₃):=
  (hz.mul (aLM ha hZ 2)).mono (by unfold L';omega)
 have hW':Slope (g+2*δ) (L'+L'+L') (cc A*cc A*aLJ (A^2) P₄):=
  ((hz.mul hz).mul (aLM ha hW 2)).mono (by unfold L';omega)
 obtain⟨Q,hq,hQ,h⟩:=a5A hu hv hU hV (aLM ha hH 2) hZ' hW' n
 refine⟨cc A*Q,by rw[map_mul,hq,mul_zero],(hz.mul hQ).mono (by unfold L';omega),?_⟩
 rw[aMf A (le_rfl:2≤2) (Or.inr hf),hy]
 convert h.left (cc (A^2)) using 1
 unfold U
 rw[map_pow]
 ring
theorem Slope.triple(h:Slope g L F):Slope g L (3*F):=by
 rw[show(3:ahI k)*F=F+F+F by ring]
 exact(h.add h).add h
theorem Slope.a5C(h:Slope g L F):Slope g L (4*F):=by
 rw[show(4:ahI k)*F=2*(2*F) by ring]
 exact h.twice.twice
theorem Slope.a5B(h:Slope g L F):Slope g L (12*F):=by
 rw[show(12:ahI k)*F=4*(3*F) by ring]
 exact h.triple.a5C
theorem a5L[CharP k 2130706433]{M:Type} [CommRing M](φ:Polynomial k →+* M):IsUnit (24:M):=by
 have hh:(24:k)≠0:=by
  simpa using (CharP.cast_eq_zero_iff k 2130706433 24).not.mpr (by decide)
 simpa only[map_ofNat] using (isUnit_iff_ne_zero.mpr hh).map (φ.comp Polynomial.C)
theorem a5J(hF:pderiv 3 F=0)
  (v:Coord→ahI k)(Q:ahI k)(hf:aeval (raise v Q) F=aeval v F)
  (hi:i≤4):
  24*aeval (raise v Q) (F*xx 3^i)=24*aeval v (F*xx 3^i)+
   (24*aeval v (pderiv 3 (F*xx 3^i)))*Q+
   12*aeval v (pderiv 3 (pderiv 3 (F*xx 3^i)))*Q^2+
   4*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (F*xx 3^i))))*Q^3+
   aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (F*xx 3^i)))))*Q^4:=by
 simp[raise] at hf
 interval_cases i<;>simp[show xx 3^4=xx 3^3*xx 3 by ring,show xx 3^3=xx 3^2*xx 3 by ring,sq,hF,raise,hf]<;>ring
theorem a5H(x:Shape)(P:Polynomial k)(v:Coord→ahI k)(Q:ahI k)
  (hi:x 3≤4):
  24*aeval (raise v Q) (monomial x P)=24*aeval v (monomial x P)+
   (24*aeval v (pderiv 3 (monomial x P)))*Q+
   12*aeval v (pderiv 3 (pderiv 3 (monomial x P)))*Q^2+
   4*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (monomial x P))))*Q^3+
   aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (monomial x P)))))*Q^4:=by
 rw[aGq]
 exact a5J (aLt x P) v Q (aLu x P v Q) hi
theorem quartic(hh:Raw.index H≤12)(v:Coord→ahI k)(Q:ahI k):
  24*aeval (raise v Q) H=24*aeval v H+
   (24*aeval v (pderiv 3 H))*Q+
   12*aeval v (pderiv 3 (pderiv 3 H))*Q^2+
   4*aeval v (pderiv 3 (pderiv 3 (pderiv 3 H)))*Q^3+
   aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H))))*Q^4:=by
 rw[H.as_sum]
 simp only[map_sum,mul_sum,sum_mul,←sum_add_distrib]
 refine sum_congr rfl fun x hx=>a5H x _ v Q ?_
 have h₀:ord x≤12:=(Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hh
 rw[ad8] at h₀
 omega
theorem a5z(hh:Raw.index H≤12)
  {Z₀:Polynomial k}
  (hf:cc B*F=2*aeval (aJH P Z₀) H)
  (hg:cc B*G=2*(cc W*aeval (aJH P Z₀) (pderiv 3 H)))
  (hr:cc B*R=cc (W^2)*aeval (aJH P Z₀) (pderiv 3 (pderiv 3 H)))
  (hz:cc B*P₃=cc (W^3)*aeval (aJH P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 H))))
  (hw:cc B*P₄=cc (W^4)*aeval (aJH P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H)))))
  (A:Polynomial k)(Q:ahI k):
  24*aeval (aLC P Z₀ A W Q) H =
   cc B*(aLJ A (12*F)+aLJ A (12*G)*Q+aLJ A (12*R)*Q^2+aLJ A (4*P₃)*Q^3+aLJ A P₄*Q^4):=by
 have h₁:=congrArg (aLJ A) hf
 have h₂:=congrArg (aLJ A) hg
 have h₃:=congrArg (aLJ A) hr
 have h₄:=congrArg (aLJ A) hz
 have h₅:=congrArg (aLJ A) hw
 simp only[map_mul,map_ofNat,algHom_C,algebraMap_eq,map_pow] at h₁ h₂ h₃ h₄ h₅
 rw[aLC,quartic hh]
 simp only[aLY,map_mul,map_ofNat]
 linear_combination -12*h₁-12*Q*h₂-12*Q^2*h₃-4*Q^3*h₄-Q^4*h₅
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem arP:∃P₃:ahI k,cc (aLv pin J μ)*P₃=
  cc ((akH pin J)^3)*aeval (aJH P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 H))) ∧
  Slope g ((γ:ℤ)+γ+δ) P₃:=by
 have hp (i:ι):aGg (pin i)^(μ i-3)∣aHn (pin i) (msg i) (pderiv 3 (pderiv 3 (pderiv 3 H))):=by
  have hx:=abG (abG (abG (ctx.adO i).divides))
  rw[Nat.sub_sub,Nat.sub_sub] at hx
  exact hx
 obtain⟨P₃,hz,hZ,_⟩:=ctx.cut hp (fun hh=>by
  have h₁:=aKW 3 hh d
  have h₂:=aBT (F:=H) (fun he=>hh (by rw[he,map_zero])) d
  omega)
 exact⟨P₃,hz,hZ.mono (by push_cast;omega)⟩
theorem aum:∃P₄:ahI k,cc (aLv pin J μ)*P₄=
  cc ((akH pin J)^4)*aeval (aJH P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H)))) ∧
  Slope g ((γ:ℤ)+γ+γ+δ) P₄:=by
 have hp (i:ι):aGg (pin i)^(μ i-4)∣aHn (pin i) (msg i) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H)))):=by
  have hx:=abG (abG (abG (abG (ctx.adO i).divides)))
  rw[Nat.sub_sub,Nat.sub_sub,Nat.sub_sub] at hx
  exact hx
 obtain⟨P₄,hw,hW,_⟩:=ctx.cut hp (fun hh=>by
  have h₁:=aBT hh d
  have h₂:=aBT (F:=H) (fun he=>hh (by rw[he,map_zero,map_zero])) d
  omega)
 exact⟨P₄,hw,hW.mono (by push_cast;omega)⟩
theorem a5G(hh:Raw.index H≤12)(n:ℕ):
  ∃A Q,Lift P Z₀ (akH pin J) H γ g (2*δ) n A Q:=by
 obtain⟨F,hf,hF,hf₀⟩:=ctx.low
 obtain⟨G,hg,hG,hg₀⟩:=ctx.middle
 obtain⟨R,hr,hR,_⟩:=ctx.high
 obtain⟨P₃,hz,hZ⟩:=ctx.arP
 obtain⟨P₄,hw,hW⟩:=ctx.aum
 obtain⟨Q,hq,hQ,h⟩:=a5I hF.a5B (by rw[map_mul,hf₀,mul_zero]) hG.a5B hR.a5B hZ.a5C hW rfl n
 have h₃:(12:Polynomial k)≠0:=
  (isUnit_of_dvd_unit (show(12:Polynomial k)∣24 from ⟨2,by norm_num⟩)
    (a5L (RingHom.id (Polynomial k)))).ne_zero
 have hn:constantCoeff (12*G)≠0:=by rw[map_mul,map_ofNat];exact mul_ne_zero h₃ hg₀
 refine⟨constantCoeff (12*G)^2,Q,pow_ne_zero _ hn,?_,hq,hQ,?_⟩
 · rw[Polynomial.natDegree_pow]
   exact Nat.mul_le_mul_left _ (aL2 hG.a5B)
 obtain⟨u,hu⟩:=(a5L (cc)).exists_left_inv
 have hv:=h.left (cc (aLv pin J μ))
 rw[←a5z hh hf hg hr hz hw] at hv
 have hx:=hv.left u
 rwa[←mul_assoc,hu,one_mul] at hx
end Hit
end aaa.aeV
end
end
/- AsterSprigAt71 -/
section
/-! Weighted contact in the label chart and the jet chart at a regular sample. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open aab
variable{v₀:Coord→ahI k}{T:ahJ k}{S:ajz k}{z:k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{Φ:Type} [Field Φ][Algebra E Φ]{φ:MvPolynomial Coord E →ₐ[E] Φ}
 {U V:Polynomial Φ}{y₀:Coord→E}{ζ:Φ}
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem a5F(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:Raw.index H≤12)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (aGn (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈axa (aKo pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w d b) H l a w d b r)
  (hb:b+e*(altitude d H+γ)=m*J.card+D.natDegree*a)
  (h₁:g*j+D.natDegree*i≤r)(h₂:2*j≤e):
  ajV φ.toRingHom (point E P) (j+1) (toE (aHC z i T)):=by
 obtain⟨A,Q,hl⟩:=ctx.a5G hh j
 refine hl.aM0 hz ctx.regular hφ (aLF.mpr fun x hx=> ?_)
 have hu:=Nat.le_of_lt_succ hx
 exact ctx.cancel hl hd hz' hs hc hr hp hb hu
  ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
  ((Nat.mul_le_mul_left 2 hu).trans h₂)
theorem a5K(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:Raw.index H≤12)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (aGn (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hb:b+e*(altitude d H+γ)=m*J.card+D.natDegree*a)
  (h₁:g*j+D.natDegree*i≤r)(h₂:2*j≤e):
  ajy φ pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w d b r ≤
   afM φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1):=by
 apply Submodule.span_le.mpr
 rintro _ ⟨T,hT,rfl⟩
 rw[SetLike.mem_coe,aNu,aMX,aMU]
 exact ctx.a5F hz hφ hh hd hz' hs hc hr hT hb h₁ h₂
end Hit
end aaa.aeV
end
end
end Arc177
section Arc178
/- AsterCoastContact71 -/
section
/-! Read the rational-span interpolation output on the regular part of the common factor. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
theorem Trace.a5E(τ:Trace ρ fam D S)
  (hh:aTz fam jets R H)(hu:Raw.index H≤12)
  (hμ:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (hφ:principal φ (toE H))
  (ha:Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
  (hy:y∈ajy φ (aSW ρ) (word ρ fam) (fun i=>m-e*μ i) H D
   (S.swap l) l a w (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) r)
  (hz:z∈aeZ (toE H) jets (akt fam jets H))
  (h₁:47205*j+D.natDegree*i≤r)(h₂:aaN (Raw.index H)*j≤e):
  y∈aeV.afM φ (jets z) (algebraMap E Φ (afd E (ρ z))) i (j+1):=by
 obtain⟨hz',hr⟩:=mem_filter.mp hz
 obtain⟨hl,hv⟩:=mem_filter.mp hz'
 rw[pderiv_map] at hr
 obtain⟨J,δ,hc,ctx⟩:=τ.hit hl hμ (aK2.mp hv) (mt aK2.mpr hr)
 have hε:aaN (Raw.index H)=1∧Raw.index H≤5∨aaN (Raw.index H)=2:=by
  unfold aaN
  split<;>omega
 have hzero:φ (toE H)=0:=(hφ _).mpr dvd_rfl
 have hne:=mul_ne_zero (aJv (aSW ρ) J) τ.nonzero
 by_cases hh8:Raw.index H≤8
 · exact ctx.triangle hne hzero hh8 hε τ.nonzero
    (dvd_mul_left ..) (fun i _=>τ.agI i) τ.clean (τ.residue z hl)
    (τ.a5q ha hc a) h₁ h₂ hy
 rw[aaN,if_neg (by omega:Raw.index H≠5)] at h₂
 exact ctx.a5K hne hzero hu τ.nonzero
  (dvd_mul_left ..) (fun i _=>τ.agI i) τ.clean (τ.residue z hl)
  (τ.a5q ha hc a) h₁ h₂ hy
end aaa.aap
end
end
/- AsterCoastClosure71 -/
section
/-! Fund the simultaneous interpolant and eliminate all possible tails. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
theorem a5D(hh:aTz fam jets R H)(hu:Raw.index H≤12):
  start (Raw.index H)≤aab.width (toE H):=by
 unfold start
 split
 · rename_i h
   exact Plane.aPE (hh.mixed h)
 exact Plane.aPF hh.full.derivative
end aaa.aap
end
end
end Arc178
end
section
-- EarlyRoute
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark abk.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
structure bgO(ρ:K →+* k) (fam:Family) (R:ahI k) (E:Type)
  [Field E][Algebra (Polynomial k) E]:Prop where
 seed:Seed fam (ajD E ρ fam) R
 small:ajh fam 131961
 table:Nonempty (Concrete k fam (ajD E ρ fam))
namespace bgO
variable{δ:ℕ}
local notation "jets" => ajD E ρ fam
open aaq
theorem aTt(h:Rich fam jets R H n)(g:bgO ρ fam R E)
  (hh:(H.totalDegree+Raw.index H)*178276≤altitude d H)
  (hd:d≤131961)(ht:ajh fam d):
  (n:ℚ)<aeP.slice H.totalDegree (Raw.index H)
   (251+H.totalDegree) (109+Raw.index H):=by
 obtain⟨P₀,hs,h₀⟩:=a6l (E:=E) ρ fam (fun {_} hz=>g.small _ hz) g.seed.count
 obtain⟨G,hb,hn,t,hg,ha⟩:=aTo h.toAtom hh hs.ne
  ((aFx hd P₀).trans_lt hs.height) h₀
  (aF7.mpr ⟨hs.degree,hs.order⟩)
 obtain⟨table⟩:=g.table
 apply aTn h table.toSetup hb hn
 intro z hz h₁ _
 obtain⟨s,hc,hs⟩:=aTj ρ fam hz
 apply aKY (aTl ρ) ((Polynomial.natDegree_map_le ..).trans (ht z hz))
  hs (μ:=fun _=>t) (H:=H) _ h₁
 · rw[sum_const,smul_eq_mul,hc,mul_comm]
   exact hg
 exact fun i=>⟨0,by rw[mul_zero,sub_zero];exact ha i⟩
theorem aTk(h:Rich fam jets R H n)(g:bgO ρ fam R E)
  (hd:ajh fam d)(hm:aKn H.totalDegree (Raw.index H) a w m e δ)
  (hg:aKm d (altitude d H) H.totalDegree (Raw.index H) a w m e δ):
  (n:ℚ)<aeP.slice H.totalDegree (Raw.index H)
   (a+H.totalDegree) (w+Raw.index H):=by
 choose μ hμ using fun i=>aIG h.toAtom (aSW ρ i) (word ρ fam i)
 obtain⟨F,hF,hn,he⟩:=hm.pick h.toAtom hμ IRSProfile.card_index hg
 obtain⟨table⟩:=g.table
 have hf:F≠0:=fun h=>hn (h ▸ dvd_zero H)
 obtain⟨x,hx⟩:=support_nonempty.mpr hf
 have hp:=(Nat.zero_le _).trans_lt (aGx.mp hF _ hx).2
 obtain⟨hb,hh⟩:=(aGA hp).mp hF
 apply aTn h table.toSetup hb hn
 intro z hz h₁ h₂
 obtain⟨s,hc,hs⟩:=aTj ρ fam hz
 exact aK4 (aTl ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
  hs hc hμ he h₁ h₂ hh
theorem aTm(g:bgO ρ fam R E)(h:Rich fam jets R H n)
  (hh:aTf d H.totalDegree (Raw.index H) n)
  (hd:d≤131961)(hf:ajh fam d):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178276≤altitude d H
 · exact hh.aTs.sound.not_ge (aTt h g he hd hf).le
 have hs:=aaa.adH.aTr H
 rcases hh.abd (altitude d H) (aFu d h.prime.ne_zero) (le_of_not_ge he)
  (aaa.adH.aTw H) hs.1 hs.2 with ⟨a,w,m,e,δ,hm,hg,hc⟩ | ⟨a,w,y,m,e,δ,hm,hg,hc⟩ | ⟨a,w,m,e,δ,hm,hg,hc⟩
 · exact hc.sound.not_ge (aTk h g hf hm hg).le
 · exact hc.sound.not_ge (aaa.adI.aTq h g.table hf hm hg).le
 exact aTu h g.seed g.table hf hm hg hc
theorem bmj(src:bgO ρ fam R E)
  (h:Rich fam jets R H n)
  (hu:Raw.index H≤4)(hb:H.totalDegree≤40):
  (akt fam jets H).card≤due (Raw.index H):=by
 obtain⟨q⟩:=src.table
 rcases a4b h.full.low hu hb with he|hc
 · exact h.graph q src.seed (aPt he) (fun _=>rfl)
 have he:(akt fam jets H).card≤primary.agx (Raw.index H):=
  le_of_not_gt (fun hm=>aTm src ⟨h.toAtom,h.full,hm⟩ hc le_rfl src.small)
 exact he.trans (by
  have hh:=h.full.low
  generalize Raw.index H=i at hu hh ⊢
  interval_cases i<;>decide+kernel)
theorem bmh(src:bgO ρ fam R E)
  (h:Rich fam jets R H n)
  (hu:Raw.index H≤4)(hb:H.totalDegree≤30):
  (akt fam jets H).card≤due (Raw.index H):=by
 exact bmj src h hu (hb.trans (by decide))
theorem bmi(src:bgO ρ fam R E)(h:Rich fam jets R H n)
  (hu:Raw.index H≤4)(hb:H.totalDegree≤40):
  (akt fam jets H).card≤due (Raw.index H):=
 src.bmj h hu hb
theorem bmk(src:bgO ρ fam R E)(h:Rich fam jets R H n)
  (hg:aWh H.totalDegree (Raw.index H)):
  (akt fam jets H).card≤primary.agx (Raw.index H):=by
 apply le_of_not_gt
 intro hb
 exact aTm src ⟨h.toAtom,h.full,hb⟩ (a4h hg) le_rfl src.small
theorem bmg(src:Source ρ fam R E)(fit:ajh fam 131961)
  (h:Rich fam jets R H (primary.agx (Raw.index H)))
  (pick:aVM fam jets R H)
  (noHigh:∀{S₀ Q:ahI k},Seed fam jets S₀→Rich fam jets S₀ Q (primary.agx (Raw.index Q)) →
   5≤Raw.index Q→Raw.index Q≤12→Q.totalDegree≤aSA.limit (Raw.index Q)→False)
  (hg:aVE H.totalDegree (Raw.index H)):
  5≤Raw.index H:=by
 by_contra! hs
 have hb:=hg
 unfold aVE at hb
 have hu:Raw.index H=3∨Raw.index H=4:=by omega
 rcases hu with hu|hu
 · apply aWc src fit h pick
   rw[hu]
   exact aVW (by omega) (by omega)
 · refine aXA src fit h pick (fun hr0 hG hg'=>
    bmk ⟨hr0,fit,src.table⟩ hG hg') noHigh ?_
   rw[hu]
   exact a4g (by omega) (by omega)
end bgO
end aaa.adI
end
end
end
section
section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
open aaq
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
theorem bmC(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hx:aaI u₁≤a4T b u₁)
  (hp:core b u₁)(hr:aeU k₀ H)
  {z₀:ℕ}(bmB:bmw b u₁ a w z₀)
  (htop:bgm.bgp H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.bem φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:aab.bet H*n<2*2*(k+1))
  (hslant:∀z∈aeZ H J I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  1000000*((a4T b u₁:ℚ)+18)<shared l k μ τ (agx b u₁ z₀ 0)
   (agx b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=afb hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=bmz hh g hn hx hp hr bmB.1 htop hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.bmA hφ hf hsep hd htop hm
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hguard:=Plane.bej hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=aay hp
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.ae1 hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ (Plane.bei hroof) (hl.trans (by decide)) hμ hk hτ hguard
  hslant
 have hA:=bmy hp hB bmB.2.1
 have hC:=bmy hp hB bmB.2.2
 refine lt_of_lt_of_le (ae0 hh g hn hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 unfold shared
 gcongr
theorem bmD(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hx:aaI u₁≤a4T b u₁)
  (hp:core b u₁)(hr:aeU k₀ H)
  {z₀:ℕ}(bmB:bmw b u₁ a w z₀)
  (htop:bgm.bgp H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.bem φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:aab.bet H*n<2*2*(k+1))
  (hslant:∀z∈aeZ H J I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  1000000*((a4T b u₁:ℚ)+18)<aa6 l k μ τ (agx b u₁ z₀ 0)
   (agx b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=afb hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=bmz hh g hn hx hp hr bmB.1 htop hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.bmA hφ hf hsep hd htop hm
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hguard:=Plane.bej hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=aay hp
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.ae3 hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ (Plane.bei hroof) (hl.trans (by decide)) hμ hk₀ hk hτ hguard
  hslant
 have hA:=bmy hp hB bmB.2.1
 have hC:=bmy hp hB bmB.2.2
 refine lt_of_lt_of_le (ae0 hh g hn hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 have hW:=aa8 μ hτ₀ (by exact_mod_cast hk₀:(0:ℚ)<k)
 unfold aa6
 gcongr
theorem bia(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hp:core b u₁)(hr:aeU k₀ H)
  {z₀:ℕ}(bmB:bmw b u₁ a w z₀)
  (htop:bgm.bgp H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)(hW:aab.bet H=3)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.bem φ l a w (n+1))
  (page:Basics b u₁ a w l e)
  (hs:bmx b u₁ z₀ 0 l e n r)
  (hd:d≤890)(he:e≤m)
  (ht:∀z∈aeZ H J I₀,∀i j:ℕ,47205*j+d*i≤r→aaN u₁*j≤m →
   h∈aeV.afM φ (J z) (algebraMap E Φ (afd E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho|ho⟩:=hs
 · rw[←hW] at hu
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   refine(ad3.abe hp page.bound hμ hk).not_gt
    (bmC hh g hn page.floor hp hr bmB htop hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · rw[←hW] at hu
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(ad3.abe hp page.bound hμ hk₀ hk).not_gt
    (bmD hh g hn page.floor hp hr bmB htop hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
end aaa.aap
end
end
end
section
section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
open aaq
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
theorem bmv(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hx:aaI u₁≤a4T b u₁)
  (hp:core b u₁)(hr:aeU k₀ H)
  (hm:u₁=5→ pderiv 2 (pderiv 3 H)≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.afq φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:aab.width H*n<6*radius u₁*(k+1))
  (hslant:∀z∈aeZ H J I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  1000000*((a4T b u₁:ℚ)+18)<aa6 l k μ τ (agx b u₁ a w)
   (agx b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=afb hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hx hp hr hφ hf
 have hv:Plane.Multiplicity φ δ (radius u₁):=by
  unfold radius
  split
  · subst u₁
    exact Plane.aPD hφ hf hsep hd hSet.model.law (hm rfl)
  · exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hguard:=Plane.ae8 hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=aay hp
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.ae3 hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
  hslant
 rw[hB.a5c,hB.a5c] at hsum
 exact lt_of_lt_of_le (ae0 hh g hn hx).1 hsum
theorem bh9(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hp:core b u₁)(hr:aeU k₀ H)
  (hm:u₁=5→ pderiv 2 (pderiv 3 H)≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.afq φ l a w (n+1))
  (page:Basics b u₁ a w l e)
  (hs:Mixed b u₁ a w l e (aab.width H) n r)
  (hd:d≤890)(he:e≤m)
  (ht:∀z∈aeZ H J I₀,∀i j:ℕ,47205*j+d*i≤r→aaN u₁*j≤m →
   h∈aeV.afM φ (J z) (algebraMap E Φ (afd E (ρ z))) i (j+1)):
  False:=by
 rcases hs with hs | hs
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   refine(ad3.abe hp page.bound hμ hk).not_gt
    (select hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(ad3.abe hp page.bound hμ hk₀ hk).not_gt
    (bmv hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
end aaa.aap
end
end
end
section
-- EarlyRoute
namespace aaa.aaq
open aeP Raw aae Finset Biv
theorem bgP{W:aEl}{b t:ℕ}
  (hl:aEO W (fun e i=>decide (aPo e i (W.agx i) true))=true)
  (h:possible W b t):aPi b t (W.agx t) true:=
 aPt (of_decide_eq_true (aP7 hl h))
end aaa.aaq
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark abk.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
namespace bgO
variable{δ:ℕ}
local notation "jets" => ajD E ρ fam
open aaq
end bgO
end aaa.adI
end
end
end
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq
open aeP Raw aae
theorem ubi:
  570000000000000*aBn 15 4+discard 16 6≤(aaP 16 6:ℚ):=by
 have h:570000000000000*180*(6*15*4^2)+fee 16 6 16 6 ≤
   720*aaP 16 6+570000000000000*180*(3*4^3):=by decide+kernel
 have hh:=aPs h
 push_cast at hh
 unfold aBn
 norm_num at hh ⊢
 exact hh
end aaa.aaq
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR
open aeP Raw aae aaq abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP E 2130706433][Infinite E]
 {fam:Family}{y:K→ Coord→E}{R H:ahI k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem aTz.bh0(hh:aTz fam y R H)
  (table:Concrete k fam y)(seed:Seed fam y R)
  (hi:Raw.index H=6)(hl:2≤H.totalDegree)(hr:H.totalDegree≤16)
  (ht:bgm.bgp (toE H)≤1)
  (hd:pderiv 2 (pderiv 3 (toE H))=0):False:=by
 let m:=max 4 (H.totalDegree-1)
 have hf:=hh.full.m5j table (hh.toAtom.short seed)
  (show Raw.index H=4+2 from hi) (show m≤17 by unfold m;omega)
  (by decide) (by decide) ht hd (by unfold m;omega) (by unfold m;omega)
  (show aBn m 4≤aBn m 4 from le_rfl)
 rcases le_or_gt H.totalDegree 15 with he|he
 · have hb:(akt fam y H).card≤aaP H.totalDegree (Raw.index H):=by
    rw[hi] at hf ⊢
    exact(Nat.cast_le (α:=ℚ)).mp (hf.trans (m5o hl he))
   exact hh.aaS.not_ge hb
 have hb:H.totalDegree=16:=by omega
 have hm:m=15:=by unfold m;omega
 rw[hi,hb,hm] at hf
 apply hh.aaS.not_ge
 rw[hb,hi]
 exact(Nat.cast_le (α:=ℚ)).mp (hf.trans (by simpa only[Nat.cast_ofNat] using ubi))
end aaa.adI
end
end
end
section
section BevelHaltProof
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open bgm adH
theorem cap₆(hu:Raw.index H=6):bgp H≤2:=by
 refine Finset.sup_le fun x hx=> ?_
 have hh:adI.ord x≤6:=(show adI.ord x≤Raw.index H from
  Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hu.le
 rw[aem]
 rw[ad8] at hh
 omega
theorem bii(hu:Raw.index H=6)(htop:bgp H=2):
  aag.aeA H=2∨aag.aeA H=3:=by
 have hlo:2≤aag.aeA H:=by
  rw[←htop]
  refine Finset.sup_le fun x hx=> ?_
  have hj:Finsupp.weight aag.tag x≤aag.aeA H:=
   Finset.le_sup (f:=Finsupp.weight aag.tag) hx
  rw[bgm.aem]
  rw[aag.aem] at hj
  omega
 have hhi:aag.aeA H≤3:=by
  refine Finset.sup_le fun x hx=> ?_
  have hh:adI.ord x≤6:=(show adI.ord x≤Raw.index H from
   Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hu.le
  rw[aag.aem]
  rw[ad8] at hh
  omega
 omega
def Options(b u:ℕ):Prop:=
 bhT b u∨u=6∧2≤b∧b≤16∧(adH.bhU b u∨bhV b u 2∧bhV b u 3)∧bhW b u
theorem Trace.bh1(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H≤12)
  (hp:bhT H.totalDegree (Raw.index H)):False:=by
 let d:=131071+D.natDegree
 have hd:d≤131961:=(Nat.add_le_add_left τ.short 131071).trans (by decide)
 have hL:altitude d H≤(H.totalDegree+Raw.index H)*178276:=by
  by_contra! he
  exact hh.high.not_ge (bgO.aTt hh.toRich g he.le hd τ.fits).le
 obtain⟨a,w,l,d₀,c,p,hfund⟩:=hp
 obtain⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩:=adH.bhZ hfund
  τ.short (aFu d hh.prime.ne_zero) hL H rfl rfl
 have hq:=(aab.ahg (toE H)).trans hh.full.index.le
 obtain⟨r,hr,hs⟩:=p.abd _ (a5D hh hu) hq
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hh.full.prime
 choose μ hμ using fun i=>aIG hh.toAtom (aSW ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=adH.bh8 hh.toAtom τ.positive
  (adH.bh5 H).1 le_rfl (adH.bh5 H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>adH.bic S P hv) hμ IRSProfile.card_index hφ hF hr
 obtain⟨table⟩:=g.table
 exact bh9 hh.full table hh.aaS hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
  ρ h₀ hroof p.toBasics (hs n hn) τ.short he
  (fun z hz i j h₁ h₂=>τ.a5E hh hu hμ hφ hallow hy hz h₁ h₂)
theorem Trace.bh2(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H≤12)
  (hu₆:Raw.index H=6)(htop:bgm.bgp H=2)
  (hp:adH.bhU H.totalDegree (Raw.index H)):False:=by
 let d:=131071+D.natDegree
 have hd:d≤131961:=(Nat.add_le_add_left τ.short 131071).trans (by decide)
 have hL:altitude d H≤(H.totalDegree+Raw.index H)*178276:=by
  by_contra! he
  exact hh.high.not_ge (bgO.aTt hh.toRich g he.le hd τ.fits).le
 obtain⟨a,w,z₀,l,d₀,c,p,hfund⟩:=hp
 obtain⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩:=adH.bhZ hfund
  τ.short (aFu d hh.prime.ne_zero) hL H rfl rfl
 obtain⟨r,hr,hs⟩:=p.abd
 have hq:aab.width (toE H)=Raw.index H:=(bik htop hu₆).trans hu₆.symm
 have hr': ∑t∈range (w+1),bgm.aaQ a w z₀ H.totalDegree (Raw.index H) (aab.width (toE H)) t*r t≤c:=by
  rw[hq];exact hr
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hh.full.prime
 choose μ hμ using fun i=>aIG hh.toAtom (aSW ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=adH.bh6 hh.toAtom τ.positive htop (adH.bh5 H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>adH.bic S P hv) hμ IRSProfile.card_index hφ hF hr'
 obtain⟨table⟩:=g.table
 exact bh9 hh.full table hh.aaS hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
  ρ h₀ hroof p.toBasics (by rw[hq];exact hs n hn) τ.short he
  (fun z hz i j h₁ h₂=>τ.a5E hh hu hμ hφ hallow hy hz h₁ h₂)
theorem Trace.bh3{r₂:ℕ}(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H≤12)
  (hu₆:Raw.index H=6)(htop:bgm.bgp H=2)
  (hpair:aag.aeA H=r₂)(hp:bhV H.totalDegree (Raw.index H) r₂):False:=by
 let d:=131071+D.natDegree
 have hd:d≤131961:=(Nat.add_le_add_left τ.short 131071).trans (by decide)
 have hL:altitude d H≤(H.totalDegree+Raw.index H)*178276:=by
  by_contra! he
  exact hh.high.not_ge (bgO.aTt hh.toRich g he.le hd τ.fits).le
 obtain⟨a,w,z₀,p₀,l,d₀,c,p,hfund⟩:=hp
 obtain⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩:=adH.bhZ hfund
  τ.short (aFu d hh.prime.ne_zero) hL H rfl rfl
 have hq:=aag.bib (E:=E) htop hu₆ hpair
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hh.full.prime
 have ho:aak H.totalDegree a w z₀ p₀ r₂:=by
  intro t
  have hv:=(aag.bil hφ (ajp hh.prime.ne_zero)
   ((ajn _).le.trans hF.ajs.size) ((ajo _).le.trans hF.ajs.width)
   ((aag.bhY H).trans htop) hF.ajs.cap ((aag.bhX H).trans hpair) hF.ajs.joint t).2
  simpa only[ajn,ajo,hu₆,hq] using hv
 obtain⟨r,hr,hs⟩:=p.abd ho
 have hr': ∑t∈range (w+1),aag.aaQ a w z₀ p₀ r₂ H.totalDegree (Raw.index H) (aag.afz r₂ (toE H)) t*r t≤c:=by
  rw[hq];exact hr
 choose μ hμ using fun i=>aIG hh.toAtom (aSW ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=adH.bh7 hh.toAtom τ.positive htop hpair hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>adH.bic S P hv) hμ IRSProfile.card_index hφ hF hr'
 obtain⟨table⟩:=g.table
 exact afp hh.full table hh.aaS hh.band (hh.toAtom.short g.seed) hφ hf
  ρ h₀ hroof hq hu₆ p (hs n hn) τ.short he
  (fun z hz i j h₁ h₂=>τ.a5E hh hu hμ hφ hallow hy hz h₁ h₂)
theorem Trace.bh4(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H≤12)
  (hu₆:Raw.index H=6)(htop:bgm.bgp (toE H)≤1)
  (hmix:pderiv 2 (pderiv 3 (toE H))≠0)(hp:bhW H.totalDegree (Raw.index H)):False:=by
 let d:=131071+D.natDegree
 have hd:d≤131961:=(Nat.add_le_add_left τ.short 131071).trans (by decide)
 have hL:altitude d H≤(H.totalDegree+Raw.index H)*178276:=by
  by_contra! he
  exact hh.high.not_ge (bgO.aTt hh.toRich g he.le hd τ.fits).le
 obtain⟨a,w,l,d₀,c,p,hfund⟩:=hp
 obtain⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩:=adH.bhZ hfund
  τ.short (aFu d hh.prime.ne_zero) hL H rfl rfl
 have hq:aab.bet (toE H)≤3:=by
  refine abk.agR.agS.mpr fun x hx=> ?_
  have h₁:adI.ord x≤6:=(abk.agR.agZ Fin.val (toE H) _ hx).trans
   (hh.full.index.le.trans hu₆.le)
  have h₂:Finsupp.weight bgm.tag x≤1:=(abk.agR.agZ bgm.tag (toE H) _ hx).trans htop
  rw[bgm.aem] at h₂
  rw[adI.ad8] at h₁
  change aab.bep x≤3
  rw[aab.ber]
  omega
 have hw:=le_antisymm hq (Plane.bel hmix)
 obtain⟨z₀,pay,r,hr,hs⟩:=p.abd
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hh.full.prime
 choose μ hμ using fun i=>aIG hh.toAtom (aSW ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=adH.bgq hh.toAtom τ.positive
  (adH.bh5 H).1 le_rfl (adH.bh5 H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>adH.bic S P hv) hμ IRSProfile.card_index hφ hF (by rw[hw];exact hr)
 obtain⟨table⟩:=g.table
 exact bia hh.full table hh.aaS hh.band (hh.toAtom.short g.seed) pay htop hmix hw hφ hf
  ρ h₀ hroof p.toBasics (hs n hn) τ.short he
  (fun z hz i j h₁ h₂=>τ.a5E hh hu hμ hφ hallow hy hz h₁ h₂)
theorem Trace.options(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H≤12)
  (hp:Options H.totalDegree (Raw.index H)):False:=by
 rcases hp with h|⟨hi,hl,hr,hc,hm⟩
 · exact τ.bh1 g hh hu h
 by_cases htop:bgp H=2
 · rcases hc with hc|⟨h₂,h₃⟩
   · exact τ.bh2 g hh hu hi htop hc
   rcases bii hi htop with hh'|hh'
   · exact τ.bh3 g hh hu hi htop hh' h₂
   · exact τ.bh3 g hh hu hi htop hh' h₃
 have ht:bgp (toE H)≤1:=by
  rw[bhY];have:=cap₆ hi;omega
 by_cases hd:pderiv 2 (pderiv 3 (toE H))=0
 · obtain⟨table⟩:=g.table
   exact hh.bh0 table g.seed hi hl hr ht hd
 exact τ.bh4 g hh hu hi ht hd hm
end aaa.aap
end
end BevelHaltProof
end
