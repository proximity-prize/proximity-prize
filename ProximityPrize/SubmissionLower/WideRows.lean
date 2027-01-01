import ProximityPrize.SubmissionLower.JetFacet
import ProximityPrize.SubmissionLower.BevelInterpolation
import ProximityPrize.SubmissionLower.Grid01
import ProximityPrize.SubmissionLower.OrdinaryGrid
import ProximityPrize.SubmissionLower.YCost18
import ProximityPrize.SubmissionLower.BevelRetries
import ProximityPrize.SubmissionLower.Arc052
import ProximityPrize.SubmissionLower.Slateord5_16
import ProximityPrize.SubmissionLower.HarvestFive18
import ProximityPrize.SubmissionLower.BevelPoint
import ProximityPrize.SubmissionLower.LinearCrop
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}

variable [Fintype ι] [CharP k 2130706433]

theorem interpolateLin (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H ≤ t₀) (hz₀ : w-Raw.index H≤z-t₀) (hQ : topPair H≤r₀) (hp₀ : w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      incrementLin a w H.totalDegree (Raw.index H) (widthLin (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roofLin φ l a w (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
  have h₁ := archive_surplusC hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := roof_incrementLin hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width) l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inr hz₀) (Or.inr hp₀) hs store_le
    (roof_startLin φ l a w) (roof_monoLin φ l a w)
    (fun _ => roof_finiteLin) (fun t _ => hr t)
    (fun P hP => project_capLin φ (shelf_full (palette_mono le_rfl stock_le (store_le hP)))) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩

end Aster71.Bevel
end
end
end
section
section Arc177
/- AsterSprigSolve12 -/
section
/-! Lift the fourth-order contact equation after rescaling the linear coefficient. -/
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{P₃ P₄:Form k}
theorem correct_four(hf:constantCoeff F=0)(hg:constantCoeff G=1)
  (hF:Slope g (-L) F)(hG:Slope g 0 G)(hH:Slope g L H)(hZ:Slope g (L+L) P₃)
  (hW:Slope g (L+L+L) P₄)(n:ℕ):
  ∃Q:Form k,constantCoeff Q=0∧Slope g (-L) Q∧Deep (n+1) (F+G*Q+H*Q^2+P₃*Q^3+P₄*Q^4):=by
 induction n with
 | zero=>
  refine⟨0,map_zero _,Slope.zero _ _,deep_one.mpr ?_⟩
  simp[hf]
 | succ n ih=>
  obtain⟨Q,hq,hQ,h⟩:=ih
  let V:=F+G*Q+H*Q^2+P₃*Q^3+P₄*Q^4
  have hv:constantCoeff V=0:=h.cc (Nat.succ_pos _)
  have hVs:Slope g (-L) V:=by
   refine((hF.quad hG hH hQ).add ?_).add ?_
   · rw[show P₃*Q^3=P₃*Q*Q*Q by ring]
     exact(((hZ.mul hQ).mul hQ).mul hQ).mono (by omega)
   rw[show P₄*Q^4=P₄*Q*Q*Q*Q by ring]
   exact((((hW.mul hQ).mul hQ).mul hQ).mul hQ).mono (by omega)
  refine⟨Q-V,by rw[map_sub,hq,hv,sub_zero],hQ.sub hVs,?_⟩
  have hx:Deep 1 (1-G-2*H*Q+H*V-P₃*(3*Q^2-3*Q*V+V^2)-P₄*(4*Q^3-6*Q^2*V+4*Q*V^2-V^3)):=by
   rw[deep_one]
   simp[hq,hg,hv]
  have he:F+G*(Q-V)+H*(Q-V)^2+P₃*(Q-V)^3+P₄*(Q-V)^4 =
    V*(1-G-2*H*Q+H*V-P₃*(3*Q^2-3*Q*V+V^2)-P₄*(4*Q^3-6*Q^2*V+4*Q*V^2-V^3)):=by unfold V;ring
  rw[he]
  exact h.mul hx
theorem solve_four(hF:Slope g ((δ:ℤ)-γ) F)(hf:constantCoeff F=0)
  (hG:Slope g δ G)(hH:Slope g ((γ:ℤ)+δ) H)
  (hZ:Slope g ((γ:ℤ)+γ+δ) P₃)(hW:Slope g ((γ:ℤ)+γ+γ+δ) P₄)
  (hA:A=constantCoeff G)(n:ℕ):
  ∃Q:Form k,constantCoeff Q=0∧Slope (g+2*δ) (-(γ:ℤ)) Q ∧
   Deep (n+1) (dial (A^2) F+dial (A^2) G*Q+dial (A^2) H*Q^2+dial (A^2) P₃*Q^3+dial (A^2) P₄*Q^4):=by
 have ha:A.natDegree≤δ:=hA.symm ▸ origin_bound hG
 let L':ℤ:=γ+δ
 let U:=shave A 2 2 F
 have hu:constantCoeff U=0:=(shave_origin ..).trans hf
 have hU:Slope (g+2*δ) (-L') U:=by
  have hx:=shave_rate ha hF (le_rfl:2≤2) (Or.inr hf)
  apply hx.mono
  unfold L'
  push_cast
  linarith
 obtain⟨V,hv,hV,hy⟩:=normalize_linear hG (show 1≤2 by decide)
 rw[←hA] at hy
 have hz:=slope_nat.mpr (TiltBound.const ha (g+2*δ))
 have hZ':Slope (g+2*δ) (L'+L') (cc A*dial (A^2) P₃):=
  (hz.mul (dial_rate ha hZ 2)).mono (by unfold L';omega)
 have hW':Slope (g+2*δ) (L'+L'+L') (cc A*cc A*dial (A^2) P₄):=
  ((hz.mul hz).mul (dial_rate ha hW 2)).mono (by unfold L';omega)
 obtain⟨Q,hq,hQ,h⟩:=correct_four hu hv hU hV (dial_rate ha hH 2) hZ' hW' n
 refine⟨cc A*Q,by rw[map_mul,hq,mul_zero],(hz.mul hQ).mono (by unfold L';omega),?_⟩
 rw[shave_eq A (le_rfl:2≤2) (Or.inr hf),hy]
 convert h.left (cc (A^2)) using 1
 unfold U
 rw[map_pow]
 ring
theorem Slope.triple(h:Slope g L F):Slope g L (3*F):=by
 rw[show(3:Form k)*F=F+F+F by ring]
 exact(h.add h).add h
theorem Slope.fourfold(h:Slope g L F):Slope g L (4*F):=by
 rw[show(4:Form k)*F=2*(2*F) by ring]
 exact h.twice.twice
theorem Slope.dozen(h:Slope g L F):Slope g L (12*F):=by
 rw[show(12:Form k)*F=4*(3*F) by ring]
 exact h.triple.fourfold
theorem unit24[CharP k 2130706433]{M:Type} [CommRing M](φ:Polynomial k →+* M):IsUnit (24:M):=by
 have hh:(24:k)≠0:=by
  simpa using (CharP.cast_eq_zero_iff k 2130706433 24).not.mpr (by decide)
 simpa only[map_ofNat] using (isUnit_iff_ne_zero.mpr hh).map (φ.comp Polynomial.C)
theorem top_four(hF:pderiv 3 F=0)
  (v:Coord→Form k)(Q:Form k)(hf:aeval (raise v Q) F=aeval v F)
  (hi:i≤4):
  24*aeval (raise v Q) (F*xx 3^i)=24*aeval v (F*xx 3^i)+
   (24*aeval v (pderiv 3 (F*xx 3^i)))*Q+
   12*aeval v (pderiv 3 (pderiv 3 (F*xx 3^i)))*Q^2+
   4*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (F*xx 3^i))))*Q^3+
   aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (F*xx 3^i)))))*Q^4:=by
 simp[raise] at hf
 interval_cases i<;>simp[show xx 3^4=xx 3^3*xx 3 by ring,show xx 3^3=xx 3^2*xx 3 by ring,sq,hF,raise,hf]<;>ring
theorem mono_four(x:Shape)(P:Polynomial k)(v:Coord→Form k)(Q:Form k)
  (hi:x 3≤4):
  24*aeval (raise v Q) (monomial x P)=24*aeval v (monomial x P)+
   (24*aeval v (pderiv 3 (monomial x P)))*Q+
   12*aeval v (pderiv 3 (pderiv 3 (monomial x P)))*Q^2+
   4*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (monomial x P))))*Q^3+
   aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (monomial x P)))))*Q^4:=by
 rw[mono_eq]
 exact top_four (bottom_der x P) v Q (bottom_fix x P v Q) hi
theorem quartic(hh:Raw.index H≤12)(v:Coord→Form k)(Q:Form k):
  24*aeval (raise v Q) H=24*aeval v H+
   (24*aeval v (pderiv 3 H))*Q+
   12*aeval v (pderiv 3 (pderiv 3 H))*Q^2+
   4*aeval v (pderiv 3 (pderiv 3 (pderiv 3 H)))*Q^3+
   aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H))))*Q^4:=by
 rw[H.as_sum]
 simp only[map_sum,mul_sum,sum_mul,←sum_add_distrib]
 refine sum_congr rfl fun x hx=>mono_four x _ v Q ?_
 have h₀:ord x≤12:=(Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hh
 rw[ord_eq] at h₀
 clear * - h₀; omega
theorem cleared_four(hh:Raw.index H≤12)
  {Z₀:Polynomial k}
  (hf:cc B*F=2*aeval (perturb P Z₀) H)
  (hg:cc B*G=2*(cc W*aeval (perturb P Z₀) (pderiv 3 H)))
  (hr:cc B*R=cc (W^2)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 H)))
  (hz:cc B*P₃=cc (W^3)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 H))))
  (hw:cc B*P₄=cc (W^4)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H)))))
  (A:Polynomial k)(Q:Form k):
  24*aeval (corrected P Z₀ A W Q) H =
   cc B*(dial A (12*F)+dial A (12*G)*Q+dial A (12*R)*Q^2+dial A (4*P₃)*Q^3+dial A P₄*Q^4):=by
 have h₁:=congrArg (dial A) hf
 have h₂:=congrArg (dial A) hg
 have h₃:=congrArg (dial A) hr
 have h₄:=congrArg (dial A) hz
 have h₅:=congrArg (dial A) hw
 simp only[map_mul,map_ofNat,algHom_C,algebraMap_eq,map_pow] at h₁ h₂ h₃ h₄ h₅
 rw[corrected,quartic hh]
 simp only[motion_eval,map_mul,map_ofNat]
 linear_combination -12*h₁-12*Q*h₂-12*Q^2*h₃-4*Q^3*h₄-Q^4*h₅
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem third:∃P₃:Form k,cc (bundle pin J μ)*P₃=
  cc ((locator pin J)^3)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 H))) ∧
  Slope g ((γ:ℤ)+γ+δ) P₃:=by
 have hp (i:ι):lineX (pin i)^(μ i-3)∣tube (pin i) (msg i) (pderiv 3 (pderiv 3 (pderiv 3 H))):=by
  have hx:=partial_drop (partial_drop (partial_drop (ctx.contact i).divides))
  rw[Nat.sub_sub,Nat.sub_sub] at hx
  exact hx
 obtain⟨P₃,hz,hZ,_⟩:=ctx.cut hp (fun hh=>by
  have h₁:=partial_height 3 hh d
  have h₂:=second_cost (F:=H) (fun he=>hh (by rw[he,map_zero])) d
  clear * - h₁ h₂; omega)
 exact⟨P₃,hz,hZ.mono (by push_cast;omega)⟩
theorem fourth:∃P₄:Form k,cc (bundle pin J μ)*P₄=
  cc ((locator pin J)^4)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H)))) ∧
  Slope g ((γ:ℤ)+γ+γ+δ) P₄:=by
 have hp (i:ι):lineX (pin i)^(μ i-4)∣tube (pin i) (msg i) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H)))):=by
  have hx:=partial_drop (partial_drop (partial_drop (partial_drop (ctx.contact i).divides)))
  rw[Nat.sub_sub,Nat.sub_sub,Nat.sub_sub] at hx
  exact hx
 obtain⟨P₄,hw,hW,_⟩:=ctx.cut hp (fun hh=>by
  have h₁:=second_cost hh d
  have h₂:=second_cost (F:=H) (fun he=>hh (by rw[he,map_zero,map_zero])) d
  omega)
 exact⟨P₄,hw,hW.mono (by push_cast;omega)⟩
theorem lift_four(hh:Raw.index H≤12)(n:ℕ):
  ∃A Q,Lift P Z₀ (locator pin J) H γ g (2*δ) n A Q:=by
 obtain⟨F,hf,hF,hf₀⟩:=ctx.low
 obtain⟨G,hg,hG,hg₀⟩:=ctx.middle
 obtain⟨R,hr,hR,_⟩:=ctx.high
 obtain⟨P₃,hz,hZ⟩:=ctx.third
 obtain⟨P₄,hw,hW⟩:=ctx.fourth
 obtain⟨Q,hq,hQ,h⟩:=solve_four hF.dozen (by rw[map_mul,hf₀,mul_zero]) hG.dozen hR.dozen hZ.fourfold hW rfl n
 have h₃:(12:Polynomial k)≠0:=
  (isUnit_of_dvd_unit (show(12:Polynomial k)∣24 from ⟨2,by norm_num⟩)
    (unit24 (RingHom.id (Polynomial k)))).ne_zero
 have hn:constantCoeff (12*G)≠0:=by rw[map_mul,map_ofNat];exact mul_ne_zero h₃ hg₀
 refine⟨constantCoeff (12*G)^2,Q,pow_ne_zero _ hn,?_,hq,hQ,?_⟩
 · rw[Polynomial.natDegree_pow]
   exact Nat.mul_le_mul_left _ (origin_bound hG.dozen)
 obtain⟨u,hu⟩:=(unit24 (cc)).exists_left_inv
 have hv:=h.left (cc (bundle pin J μ))
 rw[←cleared_four hh hf hg hr hz hw] at hv
 have hx:=hv.left u
 rwa[←mul_assoc,hu,one_mul] at hx
end Hit
end Aster71.Sprig
end
end
/- AsterSprigAt71 -/
section
/-! Weighted contact in the label chart and the jet chart at a regular sample. -/
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open Banner
variable{v₀:Coord→Form k}{T:Labels k}{S:Axis k}{z:k}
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
theorem here_four(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:Raw.index H≤12)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (localX (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈layer (archive pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w d b) H l a w d b r)
  (hb:b+e*(altitude d H+γ)=m*J.card+D.natDegree*a)
  (h₁:g*j+D.natDegree*i≤r)(h₂:2*j≤e):
  Near φ.toRingHom (point E P) (j+1) (toE (atLabel z i T)):=by
 obtain⟨A,Q,hl⟩:=ctx.lift_four hh j
 refine hl.local_order hz ctx.regular hφ (deep_iff.mpr fun x hx=> ?_)
 have hu:=Nat.le_of_lt_succ hx
 exact ctx.cancel hl hd hz' hs hc hr hp hb hu
  ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
  ((Nat.mul_le_mul_left 2 hu).trans h₂)
theorem triangle_four(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:Raw.index H≤12)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (localX (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hb:b+e*(altitude d H+γ)=m*J.card+D.natDegree*a)
  (h₁:g*j+D.natDegree*i≤r)(h₂:2*j≤e):
  towerSpace φ pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w d b r ≤
   touch φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1):=by
 apply Submodule.span_le.mpr
 rintro _ ⟨T,hT,rfl⟩
 rw[SetLike.mem_coe,touch_iff,label_coeff,germ_iff]
 exact ctx.here_four hz hφ hh hd hz' hs hc hr hT hb h₁ h₂
end Hit
end Aster71.Sprig
end
end
end Arc177
section Arc178
/- AsterCoastContact71 -/
section
/-! Read the rational-span interpolation output on the regular part of the common factor. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
theorem Trace.further(τ:Trace ρ fam D S)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H≤12)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hφ:principal φ (toE H))
  (ha:Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
  (hy:y∈towerSpace φ (grid ρ) (word ρ fam) (fun i=>m-e*μ i) H D
   (S.swap l) l a w (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) r)
  (hz:z∈clearSet (toE H) jets (hits fam jets H))
  (h₁:47215*j+D.natDegree*i≤r)(h₂:hazard (Raw.index H)*j≤e):
  y∈Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1):=by
 obtain⟨hz',hr⟩:=mem_filter.mp hz
 obtain⟨hl,hv⟩:=mem_filter.mp hz'
 rw[pderiv_map] at hr
 obtain⟨J,δ,hc,ctx⟩:=τ.hit hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
 have hε:hazard (Raw.index H)=1∧Raw.index H≤5∨hazard (Raw.index H)=2:=by
  unfold hazard
  split<;>omega
 have hzero:φ (toE H)=0:=(hφ _).mpr dvd_rfl
 have hne:=mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
 by_cases hh8:Raw.index H≤8
 · exact ctx.triangle hne hzero hh8 hε τ.nonzero
    (dvd_mul_left ..) (fun i _=>τ.sites i) τ.clean (τ.residue z hl)
    (τ.cost_eq ha hc a) h₁ h₂ hy
 rw[hazard,if_neg (by omega:Raw.index H≠5)] at h₂
 exact ctx.triangle_four hne hzero hu τ.nonzero
  (dvd_mul_left ..) (fun i _=>τ.sites i) τ.clean (τ.residue z hl)
  (τ.cost_eq ha hc a) h₁ h₂ hy
end Aster71.Swell
end
end
/- AsterCoastClosure71 -/
section
/-! Fund the simultaneous interpolant and eliminate all possible tails. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
theorem full_width(hh:PrimeCase fam jets R H)(hu:Raw.index H≤12):
  start (Raw.index H)≤Banner.width (toE H):=by
 unfold start
 split
 · rename_i h
   exact Plane.mixed_width (hh.mixed h)
 exact Plane.partial_width hh.full.derivative
end Aster71.Swell
end
end
end Arc178
end
section
section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
theorem selectBF(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hx:floorCash u₁≤cash b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hm:u₁=5→ pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*radius u₁*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((cash b u₁:ℚ)+18)<sharpened l k μ τ (price b u₁ a w)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hx hp hr hφ hf
 have hv:Plane.Multiplicity φ δ (radius u₁):=by
  unfold radius
  split
  · subst u₁
    exact Plane.mixed_multiplicity hφ hf hsep hd hSet.model.law (hm rfl)
  · exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.facet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
  hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum
theorem rejectB(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  (hm:u₁=5→ pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (page:Basics b u₁ a w l e)
  (hs:Mixed b u₁ a w l e (Banner.width H) n r)
  (hd:d≤923)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47215*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 rcases hs with hs | hs
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (select hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47215:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (selectBF hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47215:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
end Aster71.Swell
end
end
end
section

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

end Aster71.Swell
end
end
end
section
-- EarlyRoute
namespace Aster71.Tests
open Layers Raw Census Finset Biv
end Aster71.Tests
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
namespace Inlet
variable{δ:ℕ}
local notation "jets" => fieldJet E ρ fam
open Tests
end Inlet
end Aster71.Contact
end
end
end
section
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census
theorem priceSixteen:
  569250000000000*firstCost 15 4+discard 16 6≤(income 16 6:ℚ):=by
 have h:569250000000000*180*(6*15*4^2)+fee 16 6 16 6 ≤
   720*income 16 6+569250000000000*180*(3*4^3):=by decide+kernel
 have hh:=graph_cleared h
 push_cast at hh
 unfold firstCost
 norm_num at hh ⊢
 exact hh
end Aster71.Tests
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Tests Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP E 2130706433][Infinite E]
 {fam:Family}{y:K→ Coord→E}{R H:Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem PrimeCase.close_sixteen(hh:PrimeCase fam y R H)
  (table:Concrete k fam y)(seed:Seed fam y R)
  (hi:Raw.index H=6)(hl:2≤H.totalDegree)(hr:H.totalDegree≤16)
  (ht:Clipped.endWeight (toE H)≤1)
  (hd:pderiv 2 (pderiv 3 (toE H))=0):False:=by
 let m:=max 4 (H.totalDegree-1)
 have hf:=hh.full.graph_countC table (hh.toAtom.short seed)
  (show Raw.index H=4+2 from hi) (show m≤17 by unfold m;omega)
  (by decide) (by decide) ht hd (by unfold m;omega) (by unfold m;omega)
  (show firstCost m 4≤firstCost m 4 from le_rfl)
 rcases le_or_gt H.totalDegree 15 with he|he
 · have hb:(hits fam y H).card≤ income H.totalDegree (Raw.index H):=by
    rw[hi] at hf ⊢
    exact(Nat.cast_le (α:=ℚ)).mp (hf.trans (sixth_cost hl he))
   exact hh.large.not_ge hb
 have hb:H.totalDegree=16:=by omega
 have hm:m=15:=by unfold m;clear * - hl hr he; omega
 rw[hi,hb,hm] at hf
 apply hh.large.not_ge
 rw[hb,hi]
 exact(Nat.cast_le (α:=ℚ)).mp (hf.trans (by simpa only[Nat.cast_ofNat] using priceSixteen))
end Aster71.Contact
end
end
end
section
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}

variable [Fintype ι] [CharP k 2130706433]

theorem interpolateDouble (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = 2) (hQ : topPair H=r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ 2 r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      DoubleCut.incrementC a w z q₀ r₀ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₀ (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ DoubleCut.roofC φ l a w z q₀ r₀ (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤2 ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hS⟩)
  have h₁ := archive_surplusC hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := DoubleCut.roof_incrementC hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((DoubleCut.base_top H).trans hZ) hM.meter.cap ((DoubleCut.base_pair H).trans hQ) hM.meter.joint l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hs store_le
    (DoubleCut.roof_startC φ l a w z q₀ r₀) (DoubleCut.roof_monoC φ l a w z q₀ r₀)
    (fun _ => DoubleCut.roof_finiteC) (fun t _ => hr t)
    (fun P hP => DoubleCut.project_capC φ (palette_mono le_rfl (fun _ h => (caps.mp (stock_le h)).1) (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩

end Aster71.Bevel
end
end

section BevelHaltProof
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Clipped Bevel

def Options (b u : ℕ) : Prop :=
  PlanB b u ∨ u=6 ∧ 2≤b ∧ b≤16 ∧ (Bevel.PlanC b u ∨ PlanD b u 2 ∧ PlanD b u 3) ∧ PlanM b u

end Aster71.Swell
end
end BevelHaltProof
end
section
section LiftFive18
/-! Lift the fifth-order contact equation after rescaling the linear coefficient. -/
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ γ:ℕ}
variable{P₃ P₄ P₅:Form k}
-- Treat the residual V as a separate variable so its powers stay unexpanded.
private theorem nBw6(F G H P₃ P₄ P₅ Q V:Form k)
  (hv:F+G*Q+H*Q^2+P₃*Q^3+P₄*Q^4+P₅*Q^5=V):
  F+G*(Q-V)+H*(Q-V)^2+P₃*(Q-V)^3+P₄*(Q-V)^4+P₅*(Q-V)^5 =
    V*(1-G-2*H*Q+H*V-P₃*(3*Q^2-3*Q*V+V^2)-P₄*(4*Q^3-6*Q^2*V+4*Q*V^2-V^3)
     -P₅*(5*Q^4-10*Q^3*V+10*Q^2*V^2-5*Q*V^3+V^4)):=by
 linear_combination hv
theorem nh0v(hf:constantCoeff F=0)(hg:constantCoeff G=1)
  (hF:Slope g (-L) F)(hG:Slope g 0 G)(hH:Slope g L H)(hZ:Slope g (L+L) P₃)
  (hW:Slope g (L+L+L) P₄)(hX:Slope g (L+L+L+L) P₅)(n:ℕ):
  ∃Q:Form k,constantCoeff Q=0∧Slope g (-L) Q∧Deep (n+1) (F+G*Q+H*Q^2+P₃*Q^3+P₄*Q^4+P₅*Q^5):=by
 induction n with
 | zero=>
  refine⟨0,map_zero _,Slope.zero _ _,deep_one.mpr ?_⟩
  simp[hf]
 | succ n ih=>
  obtain⟨Q,hq,hQ,h⟩:=ih
  let V:=F+G*Q+H*Q^2+P₃*Q^3+P₄*Q^4+P₅*Q^5
  have hv:constantCoeff V=0:=h.cc (Nat.succ_pos _)
  have hVs:Slope g (-L) V:=by
   refine(((hF.quad hG hH hQ).add ?_).add ?_).add ?_
   · rw[show P₃*Q^3=P₃*Q*Q*Q by ring]
     exact(((hZ.mul hQ).mul hQ).mul hQ).mono (by omega)
   · rw[show P₄*Q^4=P₄*Q*Q*Q*Q by ring]
     exact((((hW.mul hQ).mul hQ).mul hQ).mul hQ).mono (by omega)
   rw[show P₅*Q^5=P₅*Q*Q*Q*Q*Q by ring]
   exact(((((hX.mul hQ).mul hQ).mul hQ).mul hQ).mul hQ).mono (by omega)
  refine⟨Q-V,by rw[map_sub,hq,hv,sub_zero],hQ.sub hVs,?_⟩
  have hx:Deep 1 (1-G-2*H*Q+H*V-P₃*(3*Q^2-3*Q*V+V^2)-P₄*(4*Q^3-6*Q^2*V+4*Q*V^2-V^3)
     -P₅*(5*Q^4-10*Q^3*V+10*Q^2*V^2-5*Q*V^3+V^4)):=by
   rw[deep_one]
   simp[hq,hg,hv]
  rw[nBw6 F G H P₃ P₄ P₅ Q V rfl]
  exact h.mul hx
theorem nB37(hF:Slope g ((δ:ℤ)-γ) F)(hf:constantCoeff F=0)
  (hG:Slope g δ G)(hH:Slope g ((γ:ℤ)+δ) H)
  (hZ:Slope g ((γ:ℤ)+γ+δ) P₃)(hW:Slope g ((γ:ℤ)+γ+γ+δ) P₄)
  (hX:Slope g ((γ:ℤ)+γ+γ+γ+δ) P₅)(hA:A=constantCoeff G)(n:ℕ):
  ∃Q:Form k,constantCoeff Q=0∧Slope (g+2*δ) (-(γ:ℤ)) Q ∧
   Deep (n+1) (dial (A^2) F+dial (A^2) G*Q+dial (A^2) H*Q^2+dial (A^2) P₃*Q^3+dial (A^2) P₄*Q^4+
    dial (A^2) P₅*Q^5):=by
 have ha:A.natDegree≤δ:=hA.symm ▸ origin_bound hG
 let L':ℤ:=γ+δ
 let U:=shave A 2 2 F
 have hu:constantCoeff U=0:=(shave_origin ..).trans hf
 have hU:Slope (g+2*δ) (-L') U:=by
  have hx:=shave_rate ha hF (le_rfl:2≤2) (Or.inr hf)
  apply hx.mono
  unfold L'
  push_cast
  linarith
 obtain⟨V,hv,hV,hy⟩:=normalize_linear hG (show 1≤2 by decide)
 rw[←hA] at hy
 have hz:=slope_nat.mpr (TiltBound.const ha (g+2*δ))
 have hZ':Slope (g+2*δ) (L'+L') (cc A*dial (A^2) P₃):=
  (hz.mul (dial_rate ha hZ 2)).mono (by unfold L';omega)
 have hW':Slope (g+2*δ) (L'+L'+L') (cc A*cc A*dial (A^2) P₄):=
  ((hz.mul hz).mul (dial_rate ha hW 2)).mono (by unfold L';omega)
 have hX':Slope (g+2*δ) (L'+L'+L'+L') (cc A*cc A*cc A*dial (A^2) P₅):=
  (((hz.mul hz).mul hz).mul (dial_rate ha hX 2)).mono (by unfold L';omega)
 obtain⟨Q,hq,hQ,h⟩:=nh0v hu hv hU hV (dial_rate ha hH 2) hZ' hW' hX' n
 refine⟨cc A*Q,by rw[map_mul,hq,mul_zero],(hz.mul hQ).mono (by unfold L';omega),?_⟩
 rw[shave_eq A (le_rfl:2≤2) (Or.inr hf),hy]
 convert h.left (cc (A^2)) using 1
 unfold U
 rw[map_pow]
 ring
theorem Slope.five18(h:Slope g L F):Slope g L (5*F):=by
 rw[show(5:Form k)*F=4*F+F by ring]
 exact h.fourfold.add h
theorem Slope.neY3(h:Slope g L F):Slope g L (20*F):=by
 rw[show(20:Form k)*F=5*(4*F) by ring]
 exact h.fourfold.five18
theorem Slope.nbz0(h:Slope g L F):Slope g L (60*F):=by
 rw[show(60:Form k)*F=5*(12*F) by ring]
 exact h.dozen.five18
theorem neY7[CharP k 2130706433]{M:Type} [CommRing M](φ:Polynomial k →+* M):IsUnit (120:M):=by
 have hh:(120:k)≠0:=by
  simpa using (CharP.cast_eq_zero_iff k 2130706433 120).not.mpr (by decide)
 simpa only[map_ofNat] using (isUnit_iff_ne_zero.mpr hh).map (φ.comp Polynomial.C)
theorem nC5s(hF:pderiv 3 F=0)
  (v:Coord→Form k)(Q:Form k)(hf:aeval (raise v Q) F=aeval v F)
  (hi:i≤5):
  120*aeval (raise v Q) (F*xx 3^i)=120*aeval v (F*xx 3^i)+
   (120*aeval v (pderiv 3 (F*xx 3^i)))*Q+
   60*aeval v (pderiv 3 (pderiv 3 (F*xx 3^i)))*Q^2+
   20*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (F*xx 3^i))))*Q^3+
   5*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (F*xx 3^i)))))*Q^4+
   aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (F*xx 3^i))))))*Q^5:=by
 have top (n:ℕ):pderiv 3 (F*xx 3^n)=(n:Form k)*(F*xx 3^(n-1)):=by
  rw[pderiv_mul,hF,pderiv_pow,pderiv_X_self]
  ring
 have down (n:ℕ) (G:Form k):pderiv 3 ((n:Form k)*G)=(n:Form k)*pderiv 3 G:=by
  rw[pderiv_mul,Derivation.map_natCast]
  ring
 simp only[top,down,map_mul,map_natCast]
 simp[raise] at hf
 interval_cases i<;>norm_num[raise,hf]<;>ring
theorem np8X(x:Shape)(P:Polynomial k)(v:Coord→Form k)(Q:Form k)
  (hi:x 3≤5):
  120*aeval (raise v Q) (monomial x P)=120*aeval v (monomial x P)+
   (120*aeval v (pderiv 3 (monomial x P)))*Q+
   60*aeval v (pderiv 3 (pderiv 3 (monomial x P)))*Q^2+
   20*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (monomial x P))))*Q^3+
   5*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (monomial x P)))))*Q^4+
   aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (monomial x P))))))*Q^5:=by
 rw[mono_eq]
 exact nC5s (bottom_der x P) v Q (bottom_fix x P v Q) hi
theorem nv92(hh:H.degreeOf 3≤5)(v:Coord→Form k)(Q:Form k):
  120*aeval (raise v Q) H=120*aeval v H+
   (120*aeval v (pderiv 3 H))*Q+
   60*aeval v (pderiv 3 (pderiv 3 H))*Q^2+
   20*aeval v (pderiv 3 (pderiv 3 (pderiv 3 H)))*Q^3+
   5*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H))))*Q^4+
   aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H)))))*Q^5:=by
 rw[H.as_sum]
 simp only[map_sum,mul_sum,sum_mul,←sum_add_distrib]
 refine sum_congr rfl fun x hx=>np8X x _ v Q ?_
 exact(le_degreeOf_of_mem_support 3 hx).trans hh
theorem nhX9(hh:H.degreeOf 3≤5)
  {Z₀:Polynomial k}
  (hf:cc B*F=2*aeval (perturb P Z₀) H)
  (hg:cc B*G=2*(cc W*aeval (perturb P Z₀) (pderiv 3 H)))
  (hr:cc B*R=cc (W^2)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 H)))
  (hz:cc B*P₃=cc (W^3)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 H))))
  (hw:cc B*P₄=cc (W^4)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H)))))
  (hx:cc B*P₅=cc (W^5)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H))))))
  (A:Polynomial k)(Q:Form k):
  120*aeval (corrected P Z₀ A W Q) H =
   cc B*(dial A (60*F)+dial A (60*G)*Q+dial A (60*R)*Q^2+dial A (20*P₃)*Q^3+dial A (5*P₄)*Q^4+
    dial A P₅*Q^5):=by
 have h₁:=congrArg (dial A) hf
 have h₂:=congrArg (dial A) hg
 have h₃:=congrArg (dial A) hr
 have h₄:=congrArg (dial A) hz
 have h₅:=congrArg (dial A) hw
 have h₆:=congrArg (dial A) hx
 simp only[map_mul,map_ofNat,algHom_C,algebraMap_eq,map_pow] at h₁ h₂ h₃ h₄ h₅ h₆
 rw[corrected,nv92 hh]
 simp only[motion_eval,map_mul,map_ofNat]
 linear_combination -60*h₁-60*Q*h₂-60*Q^2*h₃-20*Q^3*h₄-5*Q^4*h₅-Q^5*h₆
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem nc6w:∃P₅:Form k,cc (bundle pin J μ)*P₅=
  cc ((locator pin J)^5)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H))))) ∧
  Slope g ((γ:ℤ)+γ+γ+γ+δ) P₅:=by
 have hp (i:ι):lineX (pin i)^(μ i-5)∣tube (pin i) (msg i) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H))))):=by
  have hx:=partial_drop (partial_drop (partial_drop (partial_drop (partial_drop (ctx.contact i).divides))))
  rw[Nat.sub_sub,Nat.sub_sub,Nat.sub_sub,Nat.sub_sub] at hx
  exact hx
 obtain⟨P₅,hw,hW,_⟩:=ctx.cut hp (fun hh=>by
  have h₁:=partial_height 3 hh d
  have h₂:=second_cost (F:=pderiv 3 (pderiv 3 H)) (fun he=>hh (by rw[he,map_zero])) d
  have h₃:=second_cost (F:=H) (fun he=>hh (by rw[he,map_zero,map_zero,map_zero])) d
  clear * - h₁ h₂ h₃; omega)
 exact⟨P₅,hw,hW.mono (by push_cast;omega)⟩
/-- The linear normalization still costs 2δ for degree five in the last variable. -/
theorem nc9E(hh:H.degreeOf 3≤5)(n:ℕ):
  ∃A Q,Lift P Z₀ (locator pin J) H γ g (2*δ) n A Q:=by
 obtain⟨F,hf,hF,hf₀⟩:=ctx.low
 obtain⟨G,hg,hG,hg₀⟩:=ctx.middle
 obtain⟨R,hr,hR,_⟩:=ctx.high
 obtain⟨P₃,hz,hZ⟩:=ctx.third
 obtain⟨P₄,hw,hW⟩:=ctx.fourth
 obtain⟨P₅,hx,hX⟩:=ctx.nc6w
 obtain⟨Q,hq,hQ,h⟩:=nB37 hF.nbz0 (by rw[map_mul,hf₀,mul_zero]) hG.nbz0 hR.nbz0
  hZ.neY3 hW.five18 hX rfl n
 have h₃:(60:Polynomial k)≠0:=
  (isUnit_of_dvd_unit (show(60:Polynomial k)∣120 from ⟨2,by norm_num⟩)
    (neY7 (RingHom.id (Polynomial k)))).ne_zero
 have hn:constantCoeff (60*G)≠0:=by rw[map_mul,map_ofNat];exact mul_ne_zero h₃ hg₀
 refine⟨constantCoeff (60*G)^2,Q,pow_ne_zero _ hn,?_,hq,hQ,?_⟩
 · rw[Polynomial.natDegree_pow]
   exact Nat.mul_le_mul_left _ (origin_bound hG.nbz0)
 obtain⟨u,hu⟩:=(neY7 (cc)).exists_left_inv
 have hv:=h.left (cc (bundle pin J μ))
 rw[←nhX9 hh hf hg hr hz hw hx] at hv
 have hx:=hv.left u
 rwa[←mul_assoc,hu,one_mul] at hx
open Banner
variable{T:Labels k}{S:Axis k}{z:k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable{Φ:Type} [Field Φ][Algebra E Φ]{φ:MvPolynomial Coord E →ₐ[E] Φ}
variable{η:ι→ℕ}{t:ℕ}
/-- Triangle membership with extra prescribed hit multiplicities and 2j ≤ e. -/
theorem ndb9(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:H.degreeOf 3≤5)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (localX (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈archive pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b)(hhp:T∈retain H l a w d b r)
  (hm:(∑i∈J,η i)≤t)
  (hb:b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
  (h₁:g*j+D.natDegree*i≤r)(h₂:2*j≤e):
  project k φ T∈touch φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1):=by
 rw[touch_iff,label_coeff,germ_iff]
 obtain⟨A,Q,hl⟩:=ctx.nc9E hh j
 refine hl.local_order hz ctx.regular (φ:=φ.toRingHom) hφ (deep_iff.mpr fun x hx=> ?_)
 have hu:=Nat.le_of_lt_succ hx
 exact ctx.stair_cancel hl hd hz' hs hc hr hp hhp hm hb hu
  ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
  ((Nat.mul_le_mul_left 2 hu).trans h₂)
end Hit
end Aster71.Sprig
end
end LiftFive18
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open Banner
variable{v₀:Coord→Form k}{T:Labels k}{S:Axis k}{z:k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{Φ:Type} [Field Φ][Algebra E Φ]{φ:MvPolynomial Coord E →ₐ[E] Φ}
 {U V:Polynomial Φ}{y₀:Coord→E}{ζ:Φ}
variable{η:ι→ℕ}{t:ℕ}
theorem nBp9(hh:H.degreeOf 3≤1)(v:Coord→Form k)(Q:Form k):
  2*aeval (raise v Q) H=2*aeval v H+
   (2*aeval v (pderiv 3 H))*Q+
   aeval v (pderiv 3 (pderiv 3 H))*Q^2:=by
 rw[H.as_sum]
 simp only[map_sum,mul_sum,sum_mul,←sum_add_distrib]
 refine sum_congr rfl fun x hx=>mono_taylor x _ v Q ?_
 exact(degreeOf_le_iff.mp hh _ hx).trans (by decide)
theorem nhX7(hh:H.degreeOf 3≤1)
  (hf:cc B*F=2*aeval (perturb P Z₀) H)
  (hg:cc B*G=2*(cc W*aeval (perturb P Z₀) (pderiv 3 H)))
  (hr:cc B*R=cc (W^2)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 H)))
  (A:Polynomial k)(Q:Form k):
  2*aeval (corrected P Z₀ A W Q) H =
   cc B*(dial A F+dial A G*Q+dial A R*Q^2):=by
 have h₁:=congrArg (dial A) hf
 have h₂:=congrArg (dial A) hg
 have h₃:=congrArg (dial A) hr
 simp only[map_mul,map_ofNat,algHom_C,algebraMap_eq,map_pow] at h₁ h₂ h₃
 rw[corrected,nBp9 hh]
 simp only[motion_eval]
 rw[mul_add (cc B),mul_add (cc B),←mul_assoc (cc B),←mul_assoc (cc B),
  h₁,h₂,h₃]
 ring
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem nc9F(hh:H.degreeOf 3≤1)(n:ℕ):
  ∃A Q,Lift P Z₀ (locator pin J) H γ g (1*δ) n A Q:=by
 obtain⟨F,hf,hF,hf₀⟩:=ctx.low
 obtain⟨G,hg,hG,hg₀⟩:=ctx.middle
 have h₂:pderiv 3 (pderiv 3 H)=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (by have:=degreeOf_pderiv_le_sub_one 3 H;omega)
 have hr:cc (bundle pin J μ)*(0:Form k) =
   cc ((locator pin J)^2)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 H)):=by
  rw[h₂,map_zero,mul_zero,mul_zero]
 obtain⟨Q,hq,hQ,h⟩:=solve (e:=1) hF hf₀ hG (Slope.zero _ _) (Or.inl ⟨rfl,rfl⟩) rfl n
 refine⟨constantCoeff G^1,Q,pow_ne_zero _ hg₀,?_,hq,hQ,?_⟩
 · rw[Polynomial.natDegree_pow]
   exact Nat.mul_le_mul_left _ (origin_bound hG)
 apply deep_two
 rw[nhX7 hh hf hg hr]
 exact h.left _
theorem neY1(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:H.degreeOf 3≤1)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (localX (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈archive pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b)(hhp:T∈retain H l a w d b r)
  (hm:(∑i∈J,η i)≤t)
  (hb:b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
  (h₁:g*j+D.natDegree*i≤r)(h₂:1*j≤e):
  project k φ T∈touch φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1):=by
 rw[touch_iff,label_coeff,germ_iff]
 obtain⟨A,Q,hl⟩:=ctx.nc9F hh j
 refine hl.local_order hz ctx.regular (φ:=φ.toRingHom) hφ (deep_iff.mpr fun x hx=> ?_)
 have hu:=Nat.le_of_lt_succ hx
 exact ctx.stair_cancel hl hd hz' hs hc hr hp hhp hm hb hu
  ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
  ((Nat.mul_le_mul_left 1 hu).trans h₂)
end Hit
end Aster71.Sprig
end
end
section
/-! A contact trace for degrees 924 through 1107.
The two triangle bounds use the degree in the fourth coordinate. -/
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
structure JetTrace18(ρ:K →+* k) (fam:Family) (D:Polynomial k) (S:Axis k):Prop where
 positive:0<D.natDegree
 tight:D.natDegree≤1107
 floor:924≤D.natDegree
 fits:Contact.Fits fam (131071+D.natDegree)
 sites:∀i,IsCoprime D (localX (grid ρ i))
 clean:IsCoprime D S.determinant
 residue:∀z∈fam.labels,S.residue D (ρ z) ((fam.g z).map ρ)
namespace JetTrace18
variable(τ:JetTrace18 ρ fam D S)
include τ
theorem nonzero:D≠0:=fun he=>τ.positive.ne' (by rw[he,Polynomial.natDegree_zero])
theorem hit(hz:z∈fam.labels)(hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hv:eval (state ((fam.g z).map ρ)) H=0)
  (hr:eval (state ((fam.g z).map ρ)) (pderiv 3 H)≠0):
  ∃J:Finset I,∃δ:ℕ,J.card=178286 ∧
   Sprig.Hit (grid ρ) (word ρ fam) J μ H ((fam.g z).map ρ) (locator (grid ρ) J*D)
    (131071+D.natDegree) (178286-(131071+D.natDegree)) δ 47215:=by
 obtain⟨J,hJ,hits⟩:=chosen ρ fam hz
 have hp:((fam.g z).map ρ).natDegree≤131071+D.natDegree:=(Polynomial.natDegree_map_le ..).trans (τ.fits z hz)
 have hs:=regular_sum (grid_inj ρ) hp hits hμ hr
 change (∑i∈J,μ i)+(131071+D.natDegree)≤altitude (131071+D.natDegree) H+J.card at hs
 have hn:=τ.tight
 have hh:(∑i∈J,μ i)≤altitude (131071+D.natDegree) H+(178286-(131071+D.natDegree)):=by
  omega
 obtain⟨δ,he⟩:=Nat.exists_eq_add_of_le hh
 refine⟨J,δ,hJ,grid_inj ρ,by omega,hp,?_,hits,?_,hμ,he.symm,hv,hr⟩
 · refine(Polynomial.natDegree_mul_le ..).trans ?_
   rw[locator_degree,hJ]
   omega
 · intro i hi
   rw[Polynomial.eval_mul,(locator_eval _ _ (grid_inj ρ) i).mpr hi,zero_mul]
end JetTrace18
variable{G:Form k}{η:I→ℕ}{V:Submodule k (Labels k)}
variable{ε:ℕ}
theorem JetTrace18.ndb8(τ:JetTrace18 ρ fam D S)
  (hh:(ε=1∧H.degreeOf 3≤1)∨(ε=2∧H.degreeOf 3≤5))
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hη:∀i,Precision (grid ρ i) (word ρ fam i) G (η i))
  (hφ:principal φ (toE H))
  (ha:Biv.allowed (131071+D.natDegree)
   (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e)
  (hb:b=limitAt (131071+D.natDegree)
   (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e+D.natDegree*a)
  (hV:V≤archive (grid ρ) (word ρ fam) (fun i=>m-e*(μ i+η i)) H D
   (S.swap l) l a w (131071+D.natDegree) b)
  (hy:y∈fleet E (project k φ) (layer V H l a w (131071+D.natDegree) b r))
  (hz:z∈visible (toE H) (toE G) jets (hits fam jets H))
  (h₁:47215*j+D.natDegree*i≤r)(h₂:ε*j≤e):
  y∈Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1):=by
 obtain⟨hz₀,hg⟩:=mem_filter.mp hz
 obtain⟨hz',hr⟩:=mem_filter.mp hz₀
 obtain⟨hl,hv⟩:=mem_filter.mp hz'
 rw[pderiv_map] at hr
 obtain⟨J,δ,hc,ctx⟩:=τ.hit hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
 have hzero:φ (toE H)=0:=(hφ _).mpr dvd_rfl
 have hne:=mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
 have hm:(∑i∈J,η i)≤altitude (131071+D.natDegree) G:=by
  refine(roots_bound (grid_inj ρ) (mt read_zero.mpr hg)
   (μ:=η) (J:=J) ?_).trans (read_degree ctx.degree G)
  exact fun i hi=>read_order (ctx.hits i hi) (hη i).divides
 have he:b+e*(altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G+
   (178286-(131071+D.natDegree)))=m*J.card+D.natDegree*a:=by
  rw[hb,hc,←Nat.add_sub_assoc ha.1]
  unfold limitAt
  have:=ha.fee
  clear * - this; omega
 apply(show fleet E (project k φ) (layer V H l a w (131071+D.natDegree) b r) ≤
  Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1) from ?_) hy
 apply Submodule.span_le.mpr
 rintro _ ⟨T,hT,rfl⟩
 rcases hh with ⟨rfl,hu⟩ | ⟨rfl,hu⟩
 · exact ctx.neY1 hne hzero hu τ.nonzero (dvd_mul_left ..)
    (fun i _=>τ.sites i) τ.clean (τ.residue z hl) (hV hT.1) hT.2 hm he h₁ h₂
 exact ctx.ndb9 hne hzero hu τ.nonzero (dvd_mul_left ..)
  (fun i _=>τ.sites i) τ.clean (τ.residue z hl) (hV hT.1) hT.2 hm he h₁ h₂
end Aster71.Swell
end
end
end
section
section
-- TiltRates
section TiltRates
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable{L₀ L₁ t₀ δ trim₀ trim₁ X₀:ℕ}
variable{M B C J V Z₁ h₀ χ ξ:ℕ}
def atHeight(χ b x y L₁ M B V C J Z₁ h₀:ℕ):=
 decide (262144*(C-(923-h₀)*Z₁) ≤
  B*(credit χ b (mainOrder M) L₁ x y h₀-J)+V*(credit χ b (bonusOrder M) L₁ x y h₀-J)+extraWeight M*(credit χ b (extraOrder M) L₁ x y h₀-J))
/-- Discrete convexity between a height and the last two heights. -/
def Chord(h a b c:ℕ):=(923-h)*b≤a+(922-h)*c
theorem Chord.high{h a b c a' b' c':ℕ}(hx:Chord h a b c)
  (hy:Chord h a' b' c'):Chord h (max a a') (max b b') (max c c'):=by
 unfold Chord at *
 rcases le_total b b' with he|he
 · rw[max_eq_right he]
   exact hy.trans (Nat.add_le_add (le_max_right ..) (Nat.mul_le_mul_left _ (le_max_right ..)))
 rw[max_eq_left he]
 exact hx.trans (Nat.add_le_add (le_max_left ..) (Nat.mul_le_mul_left _ (le_max_left ..)))
theorem Chord.line{h:ℕ}(x y:ℕ)(hh:h≤922):
  Chord h (x+y*(131071+h)) (x+y*(131071+922)) (x+y*(131071+923)):=by
 unfold Chord
 have h₀:923-h=922-h+1:=by omega
 rw[h₀]
 have h₁:h+(922-h)=922:=by omega
 nlinarith only[congrArg (fun v:ℕ=>v*y) h₁]
theorem Chord.flat{h:ℕ}(x:ℕ)(hh:h≤922):Chord h x x x:=by
 simpa using Chord.line x 0 hh
theorem baseCredit_chord(χ b M L₁ x y h:ℕ)(hl:1≤h)(hh:h≤922):
  Chord h (baseCredit χ b M L₁ x y h) (baseCredit χ b M L₁ x y 922) (baseCredit χ b M L₁ x y 923):=by
 unfold baseCredit
 split
 · exact Chord.flat _ hh
 split
 · exact Chord.flat _ hh
 generalize (if x<y then L₁-b else 0)=g
 unfold enhanced
 dsimp only
 repeat' apply Chord.high
 all_goals split
 all_goals try first | exact Chord.flat _ hh | exact Chord.line _ _ hh
 all_goals rw[min_eq_left (by omega),min_eq_left (by decide),min_eq_left (by decide)]
 all_goals exact Chord.line _ _ hh
theorem credit_chord(χ b M L₁ x y h:ℕ)(hl:1≤h)(hh:h≤922):
  Chord h (credit χ b M L₁ x y h) (credit χ b M L₁ x y 922) (credit χ b M L₁ x y 923):=by
 unfold credit
 split
 · exact baseCredit_chord _ _ _ _ _ _ _ hl hh
 apply Chord.high (baseCredit_chord _ _ _ _ _ _ _ hl hh)
 have line (p q:ℕ):Chord h (p+q*h) (p+q*922) (p+q*923):=by
  unfold Chord
  have h₀:923-h=922-h+1:=by omega
  rw[h₀]
  have h₁:h+(922-h)=922:=by omega
  nlinarith only[congrArg (fun v:ℕ=>v*q) h₁]
 exact line _ _
theorem Chord.net{h a b c:ℕ}(hx:Chord h a b c)(hh:h≤922)(J:ℕ):
  Chord h (a-J) (b-J) (c-J):=by
 unfold Chord at *
 rw[Nat.mul_sub]
 apply Nat.sub_le_iff_le_add.mpr
 apply hx.trans
 rw[show 923-h=922-h+1 by omega,add_mul,one_mul]
 have hy:(922-h)*c≤(922-h)*((c-J)+J):=Nat.mul_le_mul_left _ (by omega)
 rw[mul_add] at hy
 omega
def grant(χ b x y L₁ M B V J h:ℕ):=
 B*(credit χ b (mainOrder M) L₁ x y h-J)+V*(credit χ b (bonusOrder M) L₁ x y h-J)+extraWeight M*(credit χ b (extraOrder M) L₁ x y h-J)
def endCheck(χ b x y L₁ M B V C J Z₁:ℕ):=
 let f:=grant χ b x y L₁ M B V J
 decide (262144*C≤f 923∧f 923≤f 922+262144*Z₁) &&
  atHeight χ b x y L₁ M B V C J Z₁ 0
theorem endCheck_sound{x y:ℕ}(ht:endCheck χ b x y L₁ M B V C J Z₁=true)
  (hs:h₀≤923):atHeight χ b x y L₁ M B V C J Z₁ h₀=true:=by
 simp only[endCheck,Bool.and_eq_true,decide_eq_true_eq] at ht
 obtain⟨⟨ha,hb⟩,hc⟩:=ht
 by_cases hlo:h₀=0
 · rwa[hlo]
 rw[atHeight,decide_eq_true_eq]
 by_cases hhi:h₀=923
 · rw[hhi,Nat.sub_self,zero_mul,Nat.sub_zero]
   exact ha
 have hh:h₀≤922:=by omega
 have he (i:ℕ):=(credit_chord χ b i L₁ x y h₀ (by omega) hh).net hh J
 let f:=grant χ b x y L₁ M B V J
 have hq:(923-h₀)*f 922≤f h₀+(922-h₀)*f 923:=by
  have hm:=he (mainOrder M)
  have hn:=he (bonusOrder M)
  have ho:=he (extraOrder M)
  unfold Chord at hm hn ho
  unfold f grant
  nlinarith only[Nat.mul_le_mul_left B hm,Nat.mul_le_mul_left V hn,Nat.mul_le_mul_left (extraWeight M) ho]
 change f 923≤f 922+262144*Z₁ at hb
 change 262144*C≤f 923 at ha
 rw[Nat.mul_sub]
 apply Nat.sub_le_iff_le_add.mpr
 apply ha.trans
 change f 923≤f h₀+_
 have hz:=Nat.mul_le_mul_left (923-h₀) hb
 rw[show 923-h₀=922-h₀+1 by omega] at hz hq ⊢
 nlinarith only[hz,hq]
def singleRefund(χ b x y L₁ M B V C J Z₁:ℕ):=
 if Z₁=0 then atHeight χ b x y L₁ M B V C J Z₁ 0
 else if endCheck χ b x y L₁ M B V C J Z₁=true then true
 else Tests.check (atHeight χ b x y L₁ M B V C J Z₁) 924
theorem singleRefund_sound{x y:ℕ}(ht:singleRefund χ b x y L₁ M B V C J Z₁=true)
  (hl:L≤J)(hs:h₀≤923):Pays χ b u L h₀ L₁ x y M B V (C-(923-h₀)*Z₁):=by
 intro ι _ μ bal
 have hh:=bal.1 (mainOrder M)
 have hh':=bal.1 (bonusOrder M)
 have hh₃:=bal.1 (extraOrder M)
 have hpay:atHeight χ b x y L₁ M B V C J Z₁ h₀=true:=by
  rw[singleRefund] at ht
  split at ht
  next h=>
   simp only[atHeight,h,mul_zero,tsub_zero,decide_eq_true_eq] at ht ⊢
   exact ht.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    (credit_up χ b (mainOrder M) L₁ x y h₀) _)) (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    (credit_up χ b (bonusOrder M) L₁ x y h₀) _))) (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    (credit_up χ b (extraOrder M) L₁ x y h₀) _)))
  split at ht
  next he=>exact endCheck_sound he hs
  exact Tests.checked ht (Nat.lt_succ_of_le hs)
 rw[atHeight,decide_eq_true_eq] at hpay
 exact hpay.trans (Nat.add_le_add (Nat.add_le_add
  (Nat.mul_le_mul_left B (show credit χ b (mainOrder M) L₁ x y h₀-J≤ ∑i,(mainOrder M-μ i) by clear * - hl hh; omega))
  (Nat.mul_le_mul_left V (show credit χ b (bonusOrder M) L₁ x y h₀-J≤ ∑i,(bonusOrder M-μ i) by omega)))
  (Nat.mul_le_mul_left (extraWeight M) (show credit χ b (extraOrder M) L₁ x y h₀-J≤ ∑i,(extraOrder M-μ i) by omega)))
def refundTest(χ b x y L₁ M B V C J Z₁:ℕ):=
 singleRefund χ b x y L₁ M B V C J Z₁ || decide (χ=31∧b=11∧M=9∧V=B∧Z₁=0∧262144*C≤B*(3145704-J-J))
theorem refund_sound{x y:ℕ}(ht:refundTest χ b x y L₁ M B V C J Z₁=true)
  (hl:L≤J)(hs:h₀≤923):Pays χ b u L h₀ L₁ x y M B V (C-(923-h₀)*Z₁):=by
 rw[refundTest,Bool.or_eq_true,decide_eq_true_eq] at ht
 rcases ht with ht|⟨rfl,rfl,rfl,rfl,rfl,hC⟩
 · exact singleRefund_sound ht hl hs
 intro ι _ μ bal
 have hv:=bal.2 rfl rfl
 simp only[mul_zero,Nat.sub_zero,show mainOrder 9=9 by decide,show bonusOrder 9=8 by decide,show extraWeight 9=0 by decide,zero_mul,add_zero]
 rw[←Nat.mul_add]
 exact hC.trans (Nat.mul_le_mul_left _ (by omega))
end Aster71.Bevel
end
end
end TiltRates
section TiltMeter
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
variable{ξ χ:ℕ}
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable{L₀ L₁ t₀ δ trim₀ trim₁ X₀:ℕ}
variable{M B C J V ξ χ Z₁ h₀:ℕ}
def adjust(b u a w _z p _t₀ r₀ L₁ y t j:ℕ):=
 min (min y (a-b-t))
  (min ((a+4*p-t-w)/3) ((a-b+4*(p-r₀)-(t-j)-(w-u))/3))
def adjustedTest(b u a w z p t₀ r₀ L₀ L₁ t j c:ℕ):=
 let trim:=adjust b u a w z p t₀ r₀ L₁ (a+w-L₀) t j
 let U:=a+w-trim
 let v:=a-b+(w-u)-(U-L₁)
 decide (L₀≤U∧U-L₁≤a-b+(w-u)∧v≤trim) &&
  checksFit a w z p trim t && checksFit (a-b) (w-u) (z-t₀) (p-r₀) v (t-j) &&
  rebateTest b u a w z p t₀ r₀ trim v t j c
theorem adjusted_sound(ht:adjustedTest b u a w z p t₀ r₀ L₀ L₁ m j c=true):
  ∃U,L₀≤U∧bill a w z p U m ≤
   c+bill (a-b) (w-u) (z-t₀) (p-r₀) (U-L₁) (m-j):=by
 unfold adjustedTest at ht
 simp only[Bool.and_eq_true,decide_eq_true_eq] at ht
 obtain⟨⟨⟨⟨hu,hv,hy⟩,h₁⟩,h₂⟩,h⟩:=ht
 refine⟨_,hu,?_⟩
 have hm:=rebate_sound hy (fit_sound h₁) (fit_sound h₂) h
 rwa[Nat.sub_sub_self hv] at hm
def meterAt(b u a w z p t₀ r₀ L₀ L₁ t j c:ℕ):=
 if z=w∧p=w∧t₀=u∧r₀=u then
  Flat.testOrder b u a w (a+w-L₀) L₁ t j c
 else adjustedTest b u a w z p t₀ r₀ L₀ L₁ t j c
theorem meterAt_sound(hb:b≤a)(hu:u≤w)
  (ht:meterAt b u a w z p t₀ r₀ L₀ L₁ m j c=true)(hl:L₀<a+w):
  ∃U,L₀≤U∧bill a w z p U m ≤
   c+bill (a-b) (w-u) (z-t₀) (p-r₀) (U-L₁) (m-j):=by
 unfold meterAt at ht
 split at ht
 next hh=>
  obtain⟨hz,hp,ht₀,hr₀⟩:=hh
  subst z p t₀ r₀
  simp only[Flat.testOrder,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain⟨⟨hz,hx,hy⟩,hc⟩:=ht
  let localY:=Flat.localTrim b u a w (a+w-L₀) m
  have hY:localY≤a+w-L₀:=min_le_left ..
  have hZ:b+u≤L₁+localY:=hz
  refine⟨a+w-localY,by clear * - hl hY; omega,?_⟩
  have hq:=Flat.step_sound (Flat.plain_of hx) (Flat.plain_of hy) hc
  rw[show a+w-localY-L₁=a-b+(w-u)-(localY+L₁-(b+u)) by clear * - hb hu hz; omega]
  exact hq
 exact adjusted_sound ht
def feeAt(b u a w z p t₀ r₀ L₀ L₁ t j c:ℕ):=
 if a+w≤L₀ then
  decide (a-b+(w-u)≤L₀-L₁) && bulkTest b u a w z p t₀ r₀ t j c
 else meterAt b u a w z p t₀ r₀ L₀ L₁ t j c
theorem feeAt_sound(ha:b≤a)(hw:u≤w)
  (hf:feeAt b u a w z p t₀ r₀ L₀ L₁ m j c=true):
  ∃U,L₀≤U∧bill a w z p U m ≤
   c+bill (a-b) (w-u) (z-t₀) (p-r₀) (U-L₁) (m-j):=by
 unfold feeAt at hf
 split at hf
 next hz=>
  rw[Bool.and_eq_true,decide_eq_true_eq] at hf
  refine⟨L₀,le_rfl,?_⟩
  rw[bill_full hz,bill_full hf.1]
  exact bulkTest_sound hf.2
 exact meterAt_sound ha hw hf (by omega)
/-- For each contact order we can enlarge the frame locally. The stock used
for the global dimension and the interpolation step keeps its original caps. -/
def slideTest(b u a w z p L₀ t₀ r₀ L₁ m e δ M B C J V ξ χ Z₁:ℕ):=
 refundTest χ b (L₀-L₁) (a-b+(w-u)) L₁ M B V C J Z₁ &&
 decide (5*ξ≤e∧b≤a∧u≤w∧t₀≤z∧r₀≤p∧L₁≤L₀) &&
 hotTest (a-b) (w-u) (z-t₀) (p-r₀) m &&
 Tests.check (fun j=>
  let test:=fun z' p' t' r'=>feeAt b u a w z' p' t' r' L₀ L₁
   (payAt m e ξ j) j (δ+C-(B*(mainOrder M-j)+V*(bonusOrder M-j)+extraWeight M*(extraOrder M-j)))
  decide ((B*(mainOrder M-j)+V*(bonusOrder M-j)+extraWeight M*(extraOrder M-j))≤δ+C) &&
  (test z p t₀ r₀ ||
   (decide (p≤w∧r₀≤u) && hotTest (a-b) (w-u) (z-t₀) (w-u) m && test z w t₀ u) ||
   (decide (p≤w∧r₀≤u∧z≤w∧t₀≤u) && hotTest (a-b) (w-u) (w-u) (w-u) m && test w w u u)))
  (b+u+1)
theorem slide_sound{L:ℕ}(h:slideTest b u a w z p L₀ t₀ r₀ L₁ m e δ M B C J V ξ χ Z₁=true)
  (hl:L≤J)(hheight:h₀≤923):Sliding χ ξ b u a w z p L₀ t₀ r₀ L₁ m e (δ+(923-h₀)*Z₁) L h₀:=by
 unfold slideTest at h
 rw[Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨he,hξ,ha,hw,hz,hp,hL⟩,ht⟩,h⟩:=h
 refine⟨hξ,ha,hw,hz,hp,hL,M,B,V,C-(923-h₀)*Z₁,refund_sound he hl hheight,fun j hj=> ?_⟩
 have hx:=Tests.checked h (Nat.lt_succ_of_le hj)
 simp only[Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hx
 rcases hx with ⟨hpay,(h₁|⟨⟨⟨h₁,h₂⟩,hh⟩,h₃⟩)|⟨⟨⟨h₁,h₂,h₃,h₄⟩,hh⟩,h₅⟩⟩
 · obtain⟨U,hu,hc⟩:=feeAt_sound ha hw h₁
   exact⟨U,z,p,t₀,r₀,hu,le_rfl,le_rfl,le_rfl,le_rfl,hz,hp,hotTest_sound ht,by clear * - hpay hc; omega⟩
 · obtain⟨U,hu,hc⟩:=feeAt_sound ha hw h₃
   exact⟨U,z,w,t₀,u,hu,le_rfl,h₁,le_rfl,h₂,hz,hw,hotTest_sound hh,by clear * - hpay hc; omega⟩
 · obtain⟨U,hu,hc⟩:=feeAt_sound ha hw h₅
   exact⟨U,w,w,u,u,hu,h₃,h₁,h₄,h₂,hw,hw,hotTest_sound hh,by clear * - hpay hc; omega⟩
end Aster71.Bevel
end
end
end TiltMeter
end
section
-- SpotReserve
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Spot
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{μ:ι→ℕ}
/-- For the sloped rows the lower bound also uses the top coefficient. -/
def quota(b _s M:ℕ):ℕ:=
 if b≤7 then
  let v:=M-(if M≤7 then 1 else 2)
  v*178286+(v-(b-2))*83858+2*131071
 else if M≤7 then (M-1)*178286+2*131071
 else if M=8∧b≤10 then 1441783
 else 0
def threshold(b u a w L₀ L₁:ℕ):ℕ:=
 if a-b+(w-u)≤L₀-L₁ then 0 else L₁
def Balance[Fintype ι](b s L:ℕ)(μ:ι→ℕ):=
 ∀M,quota b s M≤(∑i,(M-μ i))+L
structure Sliding(b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L:ℕ):Prop where
 size:b≤a
 width:u≤w
 cap:t₀≤z
 joint:r₀≤q₀
 sloped:L₁≤L₀
 high:∃n,m≤n∧DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n
 localFee:∃M v r,262144*r≤v*(quota b (threshold b u a w L₀ L₁) M-L) ∧
  ∀j≤b+u,
  bill a w z q₀ L₀ (m-e*j)+v*(M-j)≤δ+r +
   bill (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) (m-(e+1)*j)
variable[Fintype ι]{δ L:ℕ}
theorem reserve_sliding[CharP k 2130706433](h:Sliding H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ L)(bal:Balance H.totalDegree (threshold H.totalDegree (Raw.index H) a w L₀ L₁) L μ)
  (hh:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)(hH:Raw.Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  volume a w z q₀ L₀ d n≤262144*δ+finrank k (reserveC pin msg (fun i=>m-e*μ i) H a w z q₀ L₀ d n):=by
 let f (i:ι):=modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) (m-e*μ i)
 let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) (m-e*μ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=stock k a w z q₀ L₀ d n)
  (W:=reserveC pin msg (fun i=>m-e*μ i) H a w z q₀ L₀ d n) (P:=T) f (by
   intro F hF hh
   refine in_reserveC.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=modTest_zeroC.mp (hh i)
   exact⟨G,hg⟩)
 rw[stock_dim] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 obtain⟨M,v,r,cap,fee⟩:=h.localFee
 obtain⟨u,hu,hb⟩:=h.high
 have hf (i:ι):finrank k ((stock k a w z q₀ L₀ d n).map (f i)) +
   v*(M-μ i)≤δ+r:=by
  have hh':=modTest_boundC (H:=H) hh
   h.size h.width h.cap h.joint h.sloped (hp i) hb (show m-e*μ i-μ i≤u by clear * - hu; omega)
   (stock k a w z q₀ L₀ d n) stock_le
  have hl:=fee (μ i) (contact_bound hH (hp i).divides)
  rw[Nat.succ_mul,←Nat.sub_sub] at hl
  unfold f
  clear * - hh' hl; omega
 have hsum:=sum_le_sum (s:=univ) (fun i _=>hf i)
 rw[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul,mul_add] at hsum
 have bound:=cap.trans (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add.mpr (bal M)))
 exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left bound _).trans hsum)
end Aster71.Bevel.Spot
end
end
section
-- SpotCarry
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Spot
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
section
variable[Fintype ι][CharP k 2130706433]
theorem archive_sliding(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hl:a≤l)(hs₀:a≤L₀)(hs₁:a-H.totalDegree≤L₀-L₁)
  (ht:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
  (hp:∀P∈shelf k l a w z q₀ L₀,π P∈shelf k l a w z q₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:Sliding H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ (altitude (131071+D.natDegree) H))
  (bal:Balance H.totalDegree (threshold H.totalDegree (Raw.index H) a w L₀ L₁) (altitude (131071+D.natDegree) H) μ)
  (hn:altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:debitC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c <
   creditC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree):
  (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁)
   (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (store pin msg (fun i=>m-e*μ i) H D π l a w z q₀ L₀ t₀ r₀ L₁ (131071+D.natDegree)
    (n+D.natDegree*a)):=by
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=linear_lowerC a w z q₀ L₀ (131071+h) (n+h*a)
 have h₂:=residual_columnsC hn (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) h
 have h₃:=exact_rank hD (show a≤a from le_rfl) hl hs₀ w z q₀
 have h₄:=exact_rank hD (show a-b≤a from Nat.sub_le _ _) hl hs₁ (w-u) (z-t₀) (q₀-r₀)
 have h₅:=reserve_sliding hM bal ht hh hf hc (131071+h) (n+h*a)
 have h₆:=store_rank hh hD hM.size hM.width hM.cap hM.joint hM.sloped ht hp pin msg (fun i=>m-e*μ i)
  (131071+h) (n+h*a)
 exact Aster71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (degree a w z q₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) (depth a w z q₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (poles a w z q₀ L₀) (poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg
end
section
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{bdr:ℕ→ℕ}
structure Flexible(b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c:ℕ):Prop where
 meter:Sliding b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L
 labels:a≤l
 root:a≤L₀
 rest:a-b≤L₀-L₁
 whole:L+131071*(a-b)≤limitAt (131071+h) L m e
 extra:debitC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) h δ c <
  creditC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) L h
variable[Fintype ι][CharP k 2130706433]
theorem interpolateSliding(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:Clipped.endWeight H=2)(hQ:topPair H=r₀)(hS:topSlope H≤L₁)
  (hs:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hp:∀P∈shelf k l a w z q₀ L₀,π P∈shelf k l a w z q₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:∀s≤topSlope H,Balance H.totalDegree s (altitude (131071+D.natDegree) H) μ)
  (hφ:principal φ (toE H))
  (hM:Flexible H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ 2 r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   DoubleCut.incrementC a w z q₀ r₀ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₀ (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈towerSpace φ pin msg (fun i=>m-e*μ i) H D π l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈DoubleCut.roofC φ l a w z q₀ r₀ (t+1)∧y≠0:=by
 have hh':=joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧Clipped.endWeight H≤2∧topPair H≤r₀∧topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hS⟩)
 have hs':threshold H.totalDegree (Raw.index H) a w L₀ L₁≤topSlope H:=by
  unfold threshold
  split
  · exact Nat.zero_le _
  · omega
 have h₁:=archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter (bal _ hs') hM.whole hM.extra
 have hr (t:ℕ):=DoubleCut.roof_incrementC hφ (base_ne hh.prime.ne_zero)
  ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
  ((DoubleCut.base_top H).trans hZ) hM.meter.cap ((DoubleCut.base_pair H).trans hQ) hM.meter.joint l t
 simp_rw [base_degree,base_index] at hr
 obtain⟨t,hw,y,hy,hs,hn⟩:=sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hs store_le
  (DoubleCut.roof_startC φ l a w z q₀ r₀) (DoubleCut.roof_monoC φ l a w z q₀ r₀)
  (fun _=>DoubleCut.roof_finiteC) (fun t _=>hr t)
  (fun P hP=>DoubleCut.project_capC φ (palette_mono le_rfl (fun _ h=>(caps.mp (stock_le h)).1) (store_le hP))) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨store_sub h.1,h.2⟩
end
end Aster71.Bevel.Spot
end
end
section
-- SpotMeter
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Spot
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable{L₀ L₁ t₀ δ Y₀ Y₁ X₀:ℕ}
variable{M B C J:ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def slideTest(b u a w z p L₀ t₀ r₀ L₁ m e δ M B C J:ℕ):=
 decide (262144*C≤B*(quota b (threshold b u a w L₀ L₁) M-J)) &&
 decide (b≤a∧u≤w∧t₀≤z∧r₀≤p∧L₁≤L₀) &&
 hotTest (a-b) (w-u) (z-t₀) (p-r₀) m &&
 (if a+w≤L₀ then
   decide (a-b+(w-u)≤L₀-L₁) &&
   Tests.check (fun j=>decide (B*(M-j)≤δ+C) &&
    bulkTest b u a w z p t₀ r₀ (m-e*j) j (δ+C-B*(M-j))) (b+u+1)
  else
   let y:=a+w-L₀
   let v:=a-b+(w-u)-(L₀-L₁)
   decide (L₀-L₁≤a-b+(w-u)∧v≤y) &&
   checksFit a w z p y m && checksFit (a-b) (w-u) (z-t₀) (p-r₀) v m &&
   Tests.check (fun j=>decide (B*(M-j)≤δ+C) &&
    rebateTest b u a w z p t₀ r₀ y v (m-e*j) j (δ+C-B*(M-j))) (b+u+1))
end Aster71.Bevel.Spot
end
end
section
-- SpotCoverage
noncomputable section
namespace Aster71.Bevel.Spot
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {K₀:Type} [Field K₀] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form K₀} {x y:Shape} {α β:K₀}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial K₀)
local notation "xx" => MvPolynomial.X (R:=Polynomial K₀) (σ:=Coord)
open Swell Biv
variable {L₀ L₁ t₀ δ Y₀ Y₁ X₀:ℕ}
open Banner
variable {k i' h' k':ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def GoodB (b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 debitC l a w z q₀ L₀ t₀ r₀ L₁ b u n h δ c<creditC l a w z q₀ L₀ t₀ r₀ L₁ b u n L h
theorem GoodB.linear (hp:0<p+q)
  (hj:OnLine p q i j k) (hh:OnLine p q i' h' k')
  (hi:allowed (131071+i') i m e) (hd:allowed (131071+h') j m e)
  (hk:allowed (131071+k') k m e)
  (h₀:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i i') (h₁:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c k k'):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j h':=by
 have ht:=hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
 have hr:=((((((ht.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))).add
  (OnLine.fixed p q (131071*Bevel.degree a w z q₀ L₀))).add (hh.right (Bevel.depth a w z q₀ L₀))).add
  (OnLine.fixed p q (262144*δ))).add (OnLine.fixed p q c)).scale (l+1)).add
  (hh.right (Bevel.poles a w z q₀ L₀))
 have hs:=(((((ht.right (Bevel.count a w z q₀ L₀)).add (hj.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (OnLine.fixed p q (131071*Bevel.degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (hh.right (Bevel.depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).scale (l+1)).add (hh.right (Bevel.poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))
 exact hr.below.strict hs hp h₀ h₁
def cornerB (b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 decide ((l+1)*(n*valueCount (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*valueDegree a w z q₀ L₀+h*valueDepth a w z q₀ L₀+262144*δ+c)
  +h*valuePoles a w z q₀ L₀ <
  (l+1)*(n*valueCount a w z q₀ L₀+L*valueCount (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*valueDegree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+
   h*valueDepth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))+h*valuePoles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
theorem corner_soundB (ha:Model a w z q₀) (ht:Model (a-b) (w-u) (z-t₀) (q₀-r₀))
  (h₁:Fit a w z q₀ (a+w-L₀))
  (h₂:Fit (a-b) (w-u) (z-t₀) (q₀-r₀) (a-b+(w-u)-(L₀-L₁)))
  (hc:cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h=true):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:=by
 unfold GoodB
 dsimp only[debitC,creditC]
 rw[←valueCount_eq h₁ ha,←valueCount_eq h₂ ht,←valueDegree_eq h₁ ha,
  ←valueDegree_eq h₂ ht,←valueDepth_eq h₁ ha,←valueDepth_eq h₂ ht,
  ←valuePoles_eq h₁ ha,←valuePoles_eq h₂ ht]
 exact of_decide_eq_true hc
end Aster71.Bevel.Spot
end
noncomputable section
namespace Aster71.Bevel.Spot
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable {L₀ L₁ t₀ δ Y₀₀ Y₀₁ X₀:ℕ}
open Banner
variable {g g₀ g₁:ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def ready (a w z p L:ℕ):=
 modelTest a w z p && checksFit a w z p (a+w-L) 0
end Aster71.Bevel.Spot
end
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Spot
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable {L₀ L₁ t₀ δ Y₀₀ Y₀₁ X₀:ℕ}
open Banner
variable {g g₀ g₁:ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
structure Ticket where
 depth:ℕ
 scale:ℕ
 top:ℕ
 charge:ℕ
 trim:ℕ
 slope:ℕ
 weight:ℕ
 refund:ℕ
def Ticket.check (b u a w z q₀ t₀ r₀ l d c g₀ g₁ i:ℕ) (x:Ticket):=
 let L₀:=a+w-x.trim
 let L₁:=b+g₁
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁∧(g₀=g₁∨a-b+(w-u)≤L₀-L₁)) &&
 ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
 decide (d≤e∧(i=131071*b∨131994*b≤ i)∧max i (131994*b)≤j ∧
  e*(j+178286-131071)+j+131071*(a-b)≤m*178286) &&
  Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (131994*b)) 923 &&
  Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 923 &&
  slideTest b u a w z q₀ L₀ t₀ r₀ L₁ m e δ x.slope x.weight x.refund j
def FundsB (b u a w z q₀ t₀ r₀ l d c g L h:ℕ):=
 ∃L₀ L₁ m e δ,b+g≤L₁∧(b+g=L₁∨a-b+(w-u)≤L₀-L₁)∧d≤e ∧
  allowed (131071+h) L m e∧Flexible b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c
end Aster71.Bevel.Spot
end
noncomputable section
namespace Aster71.Bevel.Spot
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable {L₀ L₁ t₀ δ Y₀ Y₁ X₀:ℕ}
variable {g₀ g₁ g₂ i':ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def Coverage (b u a w z q₀ t₀ r₀ l d c i j g₀ g₁:ℕ):=
 ∀h L g,h≤923→(131071+h)*b≤L→i≤L→ L<j→ g₀≤g→ g≤g₁ →
  FundsB b u a w z q₀ t₀ r₀ l d c g L h
def pack (b u a w z q₀ t₀ r₀ l d c g₀ g₁ j:ℕ):ℕ→ List Ticket→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>x.check b u a w z q₀ t₀ r₀ l d c g₀ g₁ i &&
   pack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (x.top+1) xs
theorem Coverage.stack (h₀:Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
  (h₁:Coverage b u a w z q₀ t₀ r₀ l d c i j (g₁+1) g₂):
  Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₂:=by
 intro h L g hh hd hl hr hg hk
 rcases le_or_gt g g₁ with he|he
 · exact h₀ h L g hh hd hl hr hg he
 exact h₁ h L g hh hd hl hr he hk
def MapReady (b u a w z q₀ t₀ r₀ l d c:ℕ):=
 Coverage b u a w z q₀ t₀ r₀ l d c (131071*b) ((b+u)*178286+1) 0 u
end Aster71.Bevel.Spot
end
end
section
-- TiltOffer
section TiltOffer
section
/-! The two rational limits used at each pole node allow linear interpolation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable {θ x y z x' y' z' R R':ℚ}
def budget (b u:ℕ):=Tests.income b u-if 9≤b∧b≤14∧u=6 then 170000000000000 else 0
def fuel (b u:ℕ):=budget b u/1000000-(Tests.fee b u b u+719999999)/720000000-18
def cutTestSpec19 (c m n t x y z r:ℕ):=
 decide (923*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))
section
local infixl:65 (priority:=high) "+" => Nat.add
local infixl:65 (priority:=high) "-" => Nat.sub
local infixl:70 (priority:=high) "*" => Nat.mul
def cutTest (c m n t x y z r:ℕ):=
 Nat.blt (923*(m+n*x)*(y*z)+t*(x*r)) (c*(x*r)*(y*z))
end
private theorem cutTest_eq19 : cutTest = cutTestSpec19 := by
 funext c m n t x y z r
 apply Bool.eq_iff_iff.mpr
 simp only [cutTest,cutTestSpec19,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,decide_eq_true_eq]
 rfl
theorem cut_sound (hi:0< i) (hj:0<j) (hk:0<k) (hr:0<r)
  (h:cutTest c m n t i j k r=true):Cut c m n t i j k ((r:ℚ)/923):=by
 simp only[cutTest_eq19,cutTestSpec19,decide_eq_true_eq] at h
 have he:923*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k):=by exact_mod_cast h
 have h₁:(0:ℚ)< i:=by exact_mod_cast hi
 have h₂:(0:ℚ)<j:=by exact_mod_cast hj
 have h₃:(0:ℚ)<k:=by exact_mod_cast hk
 have h₄:(0:ℚ)<r:=by exact_mod_cast hr
 unfold Cut
 field_simp
 linarith only[he]
structure Offer (b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0≤k
 above:923*k<y
 cap:y≤923*l
 gain:Cut (fuel b u) (923*(both b u a w l+drift b u l)) (drift b u l)
  (923*both b u a w l*47215) y (y-923*k) y (y/923)
 bend:Cut (fuel b u) (923*(both b u a w l+drift b u l)) (drift b u l)
  (923*both b u a w l*hazard u) y (y-923*k) e (y/923)
end Aster71.Swell.Tilt
end
end
/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable {μ τ κ y:ℚ}
def nodeTestSpec19 (b u a w l e k y:ℕ):=
 let m:=both b u a w l
 let n:=drift b u l
 decide (923*k<y∧y≤923*l) &&
  cutTest (fuel b u) (923*(m+n)) n (923*m*47215) y (y-923*k) y y &&
  cutTest (fuel b u) (923*(m+n)) n (923*m*hazard u) y (y-923*k) e y
section
local infixl:65 (priority:=high) "+" => Nat.add
local infixl:65 (priority:=high) "-" => Nat.sub
local infixl:70 (priority:=high) "*" => Nat.mul
def nodeTest (b u a w l e k y:ℕ):=
 let m:=both b u a w l
 let n:=drift b u l
 (Nat.blt (923*k) (y) && Nat.ble (y) (923*l)) &&
  cutTest (fuel b u) (923*(m+n)) n (923*m*47215) y (y-923*k) y y &&
  cutTest (fuel b u) (923*(m+n)) n (923*m*hazard u) y (y-923*k) e y
end
private theorem nodeTest_eq19 : nodeTest = nodeTestSpec19 := by
 funext b u a w l e k y
 apply Bool.eq_iff_iff.mpr
 simp only [nodeTest,nodeTestSpec19,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,decide_eq_true_eq]
 rfl
theorem node_sound (he:0<e) (h:nodeTest b u a w l e k j=true):
  Offer b u a w l e k j:=by
 simp only[nodeTest_eq19,nodeTestSpec19,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩:=h
 have hp:=Nat.sub_pos_of_lt ha
 have hx:=cut_sound ((Nat.zero_le _).trans_lt ha) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
 have hy:=cut_sound ((Nat.zero_le _).trans_lt ha) hp he ((Nat.zero_le _).trans_lt ha) h₁
 rw[Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
 exact⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩
def Slash (c m n k:ℕ) (μ τ:ℚ):=
 ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*τ*(τ-k))<c
end Aster71.Swell.Tilt
end
end
/- AsterCoastToll71 -/
section
/-! A passing node leaves insufficient room for the regular sample count. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w:ℕ}
open Tests
variable {μ τ:ℚ}
def Suitable (b u a w l e q t r:ℕ):= ∃(k:ℕ) (y:ℚ),
 q*t<6*radius u*(k+1)∧y<r+1∧Offer b u a w l e k y
end Aster71.Swell.Tilt
end
end
noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable {x y:ℕ} {xs:List Node}
end Aster71.Swell.Tilt
end
end TiltOffer
section TiltTurn
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable {θ x y z x' y' z' R R':ℚ}
-- Split the discrete collision charge into two convex terms.
def Turn (c m n t:ℕ) (x y z r:ℚ):=
 ((m:ℚ)+n)/(r*r)+n/r+(20*923*t/((38*y+78*923*x)*z)+(923/2:ℚ)*t/(y*z))<c
theorem turn_sound (hi:0< i) (he:0<e) (hj:923*i<j)
  (h:cutTest c (923*(m+n)) n (39*923*t*j) j (j-923*i) ((38*j+40*923*i)*e) j=true):
  Turn c m n t i (j-923*i) e (j/923):=by
 have hs:=cut_sound ((Nat.zero_le _).trans_lt hj) (Nat.sub_pos_of_lt hj)
  (show 0<(38*j+40*923*i)*e by positivity) ((Nat.zero_le _).trans_lt hj) h
 have ha:(0:ℚ)< i:=by exact_mod_cast hi
 have hb:(0:ℚ)<e:=by exact_mod_cast he
 have hc:(923:ℚ)*i<j:=by exact_mod_cast hj
 have hd:=sub_pos.mpr hc
 unfold Cut at hs
 rw[Nat.cast_sub hj.le] at hs
 push_cast at hs
 unfold Turn
 rw[show((923:ℚ)*(m+n))/(j*(j/923))=((m:ℚ)+n)/((j/923)*(j/923)) by ring] at hs
 refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
 rw[show(38:ℚ)*(j-923*i)+78*923*i=38*j+40*923*i by ring]
 field_simp
<;>ring
structure OfferF (b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0<k
 above:923*k<y
 cap:y≤923*l
 gain:Cut (fuel b u) (923*(both b u a w l+drift b u l)) (drift b u l)
  (39*923*both b u a w l*47215) y (y-923*k) (38*y+40*923*k) (y/923)
 bend:Turn (fuel b u) (both b u a w l) (drift b u l)
  (both b u a w l*hazard u) k (y-923*k) e (y/923)
def nodeTestFSpec19 (b u a w l e k y:ℕ):=
 let m:=both b u a w l
 let n:=drift b u l
 decide (0<k∧923*k<y∧y≤923*l) &&
  cutTest (fuel b u) (923*(m+n)) n (39*923*m*47215) y (y-923*k) (38*y+40*923*k) y &&
  cutTest (fuel b u) (923*(m+n)) n (39*923*(m*hazard u)*y) y (y-923*k) ((38*y+40*923*k)*e) y
section
local infixl:65 (priority:=high) "+" => Nat.add
local infixl:65 (priority:=high) "-" => Nat.sub
local infixl:70 (priority:=high) "*" => Nat.mul
def nodeTestF (b u a w l e k y:ℕ):=
 let m:=both b u a w l
 let n:=drift b u l
 (Nat.blt (0) (k) && (Nat.blt (923*k) (y) && Nat.ble (y) (923*l))) &&
  cutTest (fuel b u) (923*(m+n)) n (39*923*m*47215) y (y-923*k) (38*y+40*923*k) y &&
  cutTest (fuel b u) (923*(m+n)) n (39*923*(m*hazard u)*y) y (y-923*k) ((38*y+40*923*k)*e) y
end
private theorem nodeTestF_eq19 : nodeTestF = nodeTestFSpec19 := by
 funext b u a w l e k y
 apply Bool.eq_iff_iff.mpr
 simp only [nodeTestF,nodeTestFSpec19,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,decide_eq_true_eq]
 rfl
theorem node_soundF (he:0<e) (h:nodeTestF b u a w l e k j=true):
  OfferF b u a w l e k j:=by
 simp only[nodeTestF_eq19,nodeTestFSpec19,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩:=h
 have hx:=cut_sound ((Nat.zero_le _).trans_lt ha) (Nat.sub_pos_of_lt ha)
  (show 0<38*j+40*923*k by positivity) ((Nat.zero_le _).trans_lt ha) h₀
 rw[Nat.cast_sub ha.le] at hx
 simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hx
 exact⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩
def SlashF (c m n k:ℕ) (μ τ:ℚ):=
 ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*Gauge.shiftWidth μ τ k*(τ-k))<c
open Tests
variable {μ τ:ℚ}
def SuitableF (b u a w l e q t r:ℕ):= ∃(k:ℕ) (y:ℚ),
 q*t<6*radius u*(k+1)∧y<r+1∧OfferF b u a w l e k y
end Aster71.Swell.Tilt
end
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable {x y:ℕ} {xs:List Node}
end Aster71.Swell.Tilt
end
end TiltTurn
section TiltCard
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable {x y:ℕ} {xs:List Node}
def pairTest (b u a w l e i x j y:ℕ):=
 (nodeTest b u a w l e i x && nodeTest b u a w l e j y) ||
 (nodeTestF b u a w l e i x && nodeTestF b u a w l e j y)
def chainMix (b u a w l e i x:ℕ):List Node→Bool
 | []=>decide (u*w/(6*radius u)≤ i) &&
   (nodeTest b u a w l e i x || nodeTestF b u a w l e i x)
 | ⟨j,y⟩ :: xs=>decide (i<j∧x≤y) && pairTest b u a w l e i x j y &&
   chainMix b u a w l e j y xs
def Mixed (b u a w l e q t r:ℕ):=
 Suitable b u a w l e q t r∨SuitableF b u a w l e q t r
def pageMix (b u a w l e i x:ℕ) (xs:List Node):=
 decide (floorCash u≤fuel b u∧b*a<2130706433∧a≤l∧l<18000000 ∧
  0<e∧w≤a∧w-u≤a-b) && chainMix b u a w l e i x xs
end Aster71.Swell.Tilt
end
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Tilt
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z:ℕ} {cuts:List ℕ} {xs:List Node}
structure Basics (b u a w l e:ℕ):Prop where
 floor:floorCash u≤fuel b u
 small:b*a<2130706433
 labels:a≤l
 bound:l<18000000
 positive:0<e
 large:w≤a
 residual:w-u≤a-b
structure CardD (b u a w z p r l e c:ℕ):Prop extends Basics b u a w l e where
 rule:r=2∨r=3
 supply:OrderedD b a w z p r→ ∃f:ℕ→ℕ,
  (∑t∈range (w+1),DoubleCut.incrementC a w z p r b u (2*r) t*f t)≤c ∧
   ∀t≤w,Mixed b u a w l e u t (f t)
end Aster71.Swell.Tilt
end
end TiltCard
end
section
-- TiltMoving
noncomputable section
namespace Aster71.Bevel.Tilt
set_option backward.isDefEq.respectTransparency false
open Aster71.Bevel.Spot
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{K₀:Type} [Field K₀]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form K₀}{x y:Shape}{α β:K₀}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial K₀)
local notation "xx" => MvPolynomial.X (R:=Polynomial K₀) (σ:=Coord)
open Swell Biv
variable{L₀ L₁ t₀ δ Y₀ Y₁ X₀:ℕ}
open Banner
variable{k i' h' k':ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
theorem tilt_down(ha:allowed 131071 j m e)(hl:L≤j)(hh:h≤923):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178286-(131071+h)≤j+178286-131071 by omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩
theorem tilt_line(hh:h≤923)(hline:OnLine p q 0 h 923)(hi:i=131071*b∨131994*b≤ i):
  OnLine p q i (max i ((131071+h)*b)) (max i (131994*b)):=by
 rcases hi with hi|hi
 · rw[hi,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
    max_eq_right (Nat.mul_le_mul_right b (by decide:131071≤131994))]
   exact((OnLine.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤131994 by omega)).trans hi
   rw[max_eq_left hx,max_eq_left hi]
   exact OnLine.fixed ..
variable{R δ₀ δ₁:ℕ}
theorem moving(hp:0<p+q)
  (hj:OnLine p q i j k)(hh:OnLine p q i' h' k')
  (hm:OnLine p q δ₀ δ δ₁)
  (hi:allowed (131071+i') i m e)(hd:allowed (131071+h') j m e)
  (hk:allowed (131071+k') k m e)
  (h₀:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ₀ c i i')(h₁:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ₁ c k k'):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j h':=by
 have ht:=hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
 have hr:=((((((ht.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))).add
  (OnLine.fixed p q (131071*Bevel.degree a w z q₀ L₀))).add (hh.right (Bevel.depth a w z q₀ L₀))).add
  (hm.scale 262144)).add (OnLine.fixed p q c)).scale (l+1)).add
  (hh.right (Bevel.poles a w z q₀ L₀))
 have hs:=(((((ht.right (Bevel.count a w z q₀ L₀)).add (hj.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (OnLine.fixed p q (131071*Bevel.degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (hh.right (Bevel.depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).scale (l+1)).add (hh.right (Bevel.poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))
 exact hr.below.strict hs hp h₀ h₁
theorem changing(hs:allowed 131071 j m e)
  (hi:i=131071*b∨131994*b≤ i)(hj:max i (131994*b)≤j)
  (h₀:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+923*R) c i 0)(h₁:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (131994*b)) 923)
  (h₂:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+923*R) c j 0)(h₃:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 923)
  (hh:h≤923)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(923-h)*R) c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights (Nat.zero_le _) hh
 have hx₀:OnLine p q (δ+923*R) (δ+(923-h)*R) δ:=by
  have hw:=((OnLine.fixed p q 923).sub hq (by decide) hh le_rfl).right R
  simpa only[Nat.sub_zero,Nat.sub_self,zero_mul,add_zero] using (OnLine.fixed p q δ).add hw
 have hh₀:=(max_le hl hd)
 have hx:=tilt_down hs (hh₀.trans hr) hh
 have hy:=tilt_down hs le_rfl hh
 have hA:=moving hp (tilt_line hh hq hi) hq hx₀
  (tilt_down hs (hl.trans hr) (by decide)) hx
  (tilt_down hs hj le_rfl) h₀ h₁
 have hB:=moving hp (OnLine.fixed p q j) hq hx₀
  (tilt_down hs le_rfl (by decide)) hy
  (tilt_down hs le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact moving hp hr' (OnLine.fixed r s h) (OnLine.fixed ..) hx (tilt_down hs hr hh) hy hA hB
end Aster71.Bevel.Tilt
end
end
section
-- TiltCoverage
section TiltCoverage
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable {χ:ℕ}
variable {L₀ L₁ t₀ δ Y₀₀ Y₀₁ X₀:ℕ}
open Banner
variable {g g₀ g₁:ℕ}
structure Ticket where
 depth:ℕ
 scale:ℕ
 top:ℕ
 charge:ℕ
 trim:ℕ
 slope:ℕ
 weight:ℕ
 refund:ℕ
 bonus:ℕ
 rate:ℕ
 cost:ℕ
def Ticket.check (b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ i:ℕ) (x:Ticket):=
 let L₀:=a+w-x.trim
 let L₁:=b+g₁
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁∧(g₀=g₁∨a-b+(w-u)≤L₀-L₁)) &&
 ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
 decide (d+5*x.rate≤e∧(x.rate=0∨(9≤b∧b≤14∧(χ%100=10∨χ%100=20)))∧(i=131071*b∨131994*b≤ i)∧max i (131994*b)≤j ∧
  e*(j+178286-131071)+j+131071*(a-b)≤m*178286) &&
  Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+923*x.cost) c i 0 && Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (131994*b)) 923 &&
  Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+923*x.cost) c j 0 && Spot.cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 923 &&
  slideTest b u a w z q₀ L₀ t₀ r₀ L₁ m e δ x.slope x.weight x.refund j x.bonus x.rate χ x.cost
def FundsB (b u a w z q₀ t₀ r₀ l d c χ g L h:ℕ):=
 ∃L₀ L₁ m e δ ξ,b+g≤L₁∧(b+g=L₁∨a-b+(w-u)≤L₀-L₁)∧d+5*ξ≤e∧(ξ=0∨(9≤b∧b≤14∧(χ%100=10∨χ%100=20))) ∧
  allowed (131071+h) L m e∧Flexible χ ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c
end Aster71.Bevel.Tilt
end
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable {χ:ℕ}
variable {L₀ L₁ t₀ δ Y₀ Y₁ X₀:ℕ}
variable {g₀ g₁ g₂ i':ℕ}
def Coverage (b u a w z q₀ t₀ r₀ l d c χ i j g₀ g₁:ℕ):=
 ∀h L g,h≤923→(131071+h)*b≤L→i≤L→ L<j→ g₀≤g→ g≤g₁ →
  FundsB b u a w z q₀ t₀ r₀ l d c χ g L h
def pack (b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ j:ℕ):ℕ→ List Ticket→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>x.check b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ i &&
   pack b u a w z q₀ t₀ r₀ l d c χ g₀ g₁ j (x.top+1) xs
theorem Coverage.stack (h₀:Coverage b u a w z q₀ t₀ r₀ l d c χ i j g₀ g₁)
  (h₁:Coverage b u a w z q₀ t₀ r₀ l d c χ i j (g₁+1) g₂):
  Coverage b u a w z q₀ t₀ r₀ l d c χ i j g₀ g₂:=by
 intro h L g hh hd hl hr hg hk
 rcases le_or_gt g g₁ with he|he
 · exact h₀ h L g hh hd hl hr hg he
 exact h₁ h L g hh hd hl hr he hk
def MapReady (b u a w z q₀ t₀ r₀ l d c χ:ℕ):=
 Coverage b u a w z q₀ t₀ r₀ l d c χ (131071*b) ((b+u)*178286+1) 0 u
theorem choose_funds (hm:MapReady b u a w z q₀ t₀ r₀ l d c χ)
  (hh:h≤923) (hd:(131071+h)*b≤L) (hr:L≤(b+u)*178286) (H:Form k)
  (hb:H.totalDegree=b) (hu:Raw.index H=u):
  ∃L₀ L₁ m e δ ξ,topSlope H≤L₁∧(topSlope H=L₁∨a-b+(w-u)≤L₀-L₁)∧d+5*ξ≤e∧(ξ=0∨(9≤b∧b≤14∧(χ%100=10∨χ%100=20))) ∧
   allowed (131071+h) L m e∧Flexible χ ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c:=by
 have⟨hs,ht⟩:=slope_range H
 rw[hb] at hs
 rw[hb,hu] at ht
 have hx:=hm h L (topSlope H-b) hh hd ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
  (Nat.lt_succ_of_le hr) (Nat.zero_le _) (by omega)
 rwa[FundsB,Nat.add_sub_of_le hs] at hx
def firstSlope (χ i:ℕ):=if (χ=14∨χ=16) then 3 else 0
end Aster71.Bevel.Tilt
end
end
end TiltCoverage
section TiltPlans
namespace Aster71.Bevel.Tilt
def PlanD (b u r:ℕ):= ∃a w z p l d c,Swell.Tilt.CardD b u a w z p r l d c ∧
 MapReady b u a w z p 2 r l d c 0 ∧
 (b=11→MapReady b u a w z p 2 r l d c 1)
end Aster71.Bevel.Tilt
end TiltPlans
namespace Aster71.Swell
def Affine.Span (b u r χ i j:ℕ):= ∃a w z p l d c,
  (∀q cut:Bool,Affine.CardD ((χ,r,if q=true∧r=2 then cut else false),q) b u a w z p r l d c)∧Bevel.Tilt.Coverage b u a w z p 2 r l d c χ i j (Bevel.Tilt.firstSlope χ j) u
def Affine.Window (b u r χ i j:ℕ):=
 ∀L,i≤L→ L<j→ Affine.Span b u r χ L (L+1)
def Affine.Plan (b u r χ:ℕ):=
 Affine.Window b u r χ (131071*b) ((b+u)*178286+1)
end Aster71.Swell
end
section
section
section
namespace Aster71.Bevel.Tilt
def Tidal(b u r χ:ℕ):= ∃a w z p l d c,Swell.Tilt.CardD b u a w z p r l d c ∧
 MapReady b u a w z p 2 r l d c χ
end Aster71.Bevel.Tilt
end
section
-- QuadEdge
section
set_option maxHeartbeats 450000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
theorem edge_four(h:lineX α^m∣tube α β H)(hm:n+2≤ m)(hn:n+4≤14)
  (ho:Raw.index H≤6):
  Sharp α β (pd 2 (pd 2 H)) 2 (n+2) ∧
   Sharp α β (pd 3 H) 3 (n+3):=by
 have s11_:Back α (pd 1 (pd 1 (tube α β (H)))) 2 (n+2):=front (r:=2) (n:=(n+2)) (partial_local 1 (partial_local 1 h)) (by omega)
 have s_:Sharp α β (H) 6 (n+4):=front (r:=6) (n:=(n+4)) h (by omega)
 have s_0:Sharp α β (pd 0 (H)) 6 (n+3):=Sharp.down (n:=(n+3)) (r:=6) s_ ho (by omega)
 have s_00:Sharp α β (pd 0 (pd 0 (H))) 6 (n+2):=Sharp.down (n:=(n+2)) (r:=6) s_0 ((index_lo 0 ho).trans (by decide:6-(0:Coord).val≤6)) (by omega)
 have s1_:Back α (pd 1 (tube α β (H))) 4 (n+3):=front (r:=4) (n:=(n+3)) (partial_local 1 h) (by omega)
 have s_2:Sharp α β (pd 2 (H)) 4 (n+3):=back2_ (r:=4) (n:=(n+3)) s1_ s_0
 have s_02:Sharp α β (pd 0 (pd 2 (H))) 4 (n+2):=Sharp.down (n:=(n+2)) (r:=4) s_2 ((index_lo 2 ho).trans (by decide:6-(2:Coord).val≤4)) (by omega)
 have s_20:Sharp α β (pd 2 (pd 0 (H))) 4 (n+2):=by rw[pderiv_comm 2 0 (H)];exact s_02
 have s1_0:Back α (pd 1 (tube α β (pd 0 (H)))) 4 (n+2):=merge2 (r:=4) (n:=(n+2)) s_00 s_20
 have s1_2:Back α (pd 1 (tube α β (pd 2 (H)))) 2 (n+2):=nb6R (r:=2) (n:=(n+2)) s11_ s1_0
 have s_22:Sharp α β (pd 2 (pd 2 (H))) 2 (n+2):=back2_ (r:=2) (n:=(n+2)) s1_2 s_02
 have s2_:Back α (pd 2 (tube α β (H))) 3 (n+3):=front (r:=3) (n:=(n+3)) (partial_local 2 h) (by omega)
 have s_3:Sharp α β (pd 3 (H)) 3 (n+3):=back3_ (r:=3) (n:=(n+3)) s2_ s_0
 exact⟨s_22,s_3⟩
end Triple
end Aster71.Contact
end
end
-- QuadToll
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
theorem row11(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hM:n+2+2≤4+m):lineX α^2 ∣
   1*pair α β (pd 0 (pd 0 (H))) n 6+(-4)*pair α β (pd 0 (pd 2 (H))) n 4+4*pair α β (pd 2 (pd 2 (H))) n 2:=by
 have hd:lineX α^(n+2+2)∣lineX α^4*iter 0 n (pd 1 (pd 1 (tube α β H))):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 (partial_local 1 h)))
 obtain⟨b00,e00⟩:=twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((index_lo 0 ((index_lo 0 ho).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6))
 obtain⟨b02,e02⟩:=twice (α:=α) (β:=β) n 4 (pd 0 (pd 2 (H))) ((index_lo 0 ((index_lo 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(0:Coord).val≤4))
 obtain⟨b22,e22⟩:=twice (α:=α) (β:=β) n 2 (pd 2 (pd 2 (H))) ((index_lo 2 ((index_lo 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(2:Coord).val≤2))
 apply clean_row (H:=1*b00+(-4)*b02+4*b22) hd
 simp only[jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
  na01,na1F,na1G,zero4 2 2 2 2 ho Dp Dp,map_zero,iter_null]
 rw[pow_add (lineX α) n 2]
 linear_combination 1*lineX α^2*e00+(-4)*lineX α^2*e02+4*lineX α^2*e22
end Triple
end Aster71.Contact
end
end
end
end
end
section
section
section
section QuadraticContact
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
theorem second_identity:
  36*(lineX α*tube α β (pd 3 (pd 3 H))) =
  lineX α*pd 2 (pd 2 (tube α β H)) -
  2*pd 2 (pd 3 (tube α β H)) +
  lineX α^7*tube α β (pd 0 (pd 0 H)):=by
 simp only[jet2,jet3,map_add,pderiv_mul,numeral,lp,zero_mul,zero_add,pderiv_comm]
 ring1
variable[CharP k 2130706433]
theorem second_drop(h:lineX α^m∣tube α β H):
  lineX α^(min m 7-1)∣tube α β (pd 3 (pd 3 H)):=by
 apply cancel_line (m:=min m 7) (w:=1)
 rw[pow_one]
 apply strip_unit (small_unit (n:=36) Dp Dp)
 rw[Nat.cast_ofNat,second_identity]
 have h':=dvd_trans (pow_dvd_pow (lineX α) (min_le_left m 7)) h
 exact dvd_add (dvd_sub (dvd_mul_of_dvd_right (partial_local 2 (partial_local 2 h')) _)
  (dvd_mul_of_dvd_right (partial_local 2 (partial_local 3 h')) _))
  (dvd_trans (pow_dvd_pow (lineX α) (min_le_right m 7)) (dvd_mul_right ..))
theorem second_ne(ht:Clipped.endWeight H=2):
  pd 3 (pd 3 H)≠0:=by
 rw[Clipped.endWeight_eq] at ht
 have hx:∃x∈H.support,1<x 3:=by
  by_contra! h
  have:=(degreeOf_le_iff.mpr h:H.degreeOf 3≤1)
  omega
 obtain⟨x,hx,h⟩:=hx
 have h₂:=(le_degreeOf_of_mem_support 3 hx).trans ht.le
 obtain⟨y,rfl⟩:=lower_term (show 0<x 3 by omega)
 simp only[Finsupp.add_apply,Finsupp.single_eq_same] at h h₂
 obtain⟨z,rfl⟩:=lower_term (show 0<y 3 by omega)
 simp only[Finsupp.add_apply,Finsupp.single_eq_same] at h₂
 have hz:z 3=0:=by omega
 intro he
 have hzero:=congrArg (fun f:Form k=>f.coeff z) he
 have hunit:(1:Polynomial k)+1≠0:=by
  have h₀:(2:k)≠0:=by
   exact_mod_cast (CharP.cast_eq_zero_iff k 2130706433 2).not.mpr Dp
  rw[one_add_one_eq_two,←map_ofNat (Polynomial.C (R:=k))]
  exact Polynomial.C_ne_zero.mpr h₀
 simp only[coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,hz,zero_add,Nat.cast_one,
  Nat.cast_zero,mul_one] at hzero
 exact mul_ne_zero (mem_support_iff.mp hx) hunit hzero
end Triple
end Aster71.Contact
end
end QuadraticContact
section TripleReserve
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv
end Aster71.Swell
end
end TripleReserve
end
-- TripleCost
section
section TripleCost
set_option maxHeartbeats 420000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
theorem flat_crest(hu:Raw.index H≤6)(hd:H.totalDegree≤251):
  (crest H).totalDegree≤251∧Raw.index (crest H)≤0:=by
 have drop (i:Coord) (F:Form k):(pd i F).totalDegree≤F.totalDegree:=by
  apply Finset.sup_le
  intro x hx
  have he:=mem_support_iff.mp hx
  rw[coeff_pderiv] at he
  have hl:(x+Finsupp.single i 1).degree≤F.totalDegree:=
   le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul he))
  rw[map_add Finsupp.degree] at hl
  exact(Nat.le_add_right _ _).trans hl
 have hd' (i j q:Coord):(pd i (pd j (pd q H))).totalDegree≤251:=
  (drop i _).trans ((drop j _).trans ((drop q H).trans hd))
 have hb (i j q:Coord) (hv:i.val+j.val+q.val=6):
   pd i (pd j (pd q H))∈box k 251 0 0:=by
  have ht:=index_lo i (index_lo j (index_lo q hu))
  exact full_box.mpr ⟨hd' _ _ _,by omega⟩
 apply full_box.mp
 unfold crest
 have step (i j q:Coord) (hv:i.val+j.val+q.val=6) (t:ℕ):
   (t:Form k)* pd i (pd j (pd q H))∈box k 251 0 0:=by
  induction t with
  | zero=>rw[Nat.cast_zero,zero_mul];exact Submodule.zero_mem _
  | succ t ih=>rw[Nat.cast_succ,add_mul,one_mul];exact Submodule.add_mem _ ih (hb i j q hv)
 exact Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _
  (by simpa only[Nat.cast_ofNat] using step 2 2 2 Dp 8)
  (by simpa only[Nat.cast_ofNat] using step 1 2 3 Dp 72))
  (by simpa only[Nat.cast_ofNat] using step 0 3 3 Dp 108))
theorem crest_height{P:Polynomial k}(hp:P.natDegree≤d)
  (hn:eval (state P) (crest H)≠0):
  (eval (state P) (crest H)).natDegree+3*d≤altitude d H:=by
 have term (i j q:Coord) (n:ℕ):
   (eval (state P) ((n:Form k)*pd i (pd j (pd q H)))).natDegree≤altitude d H-3*d:=by
  by_cases he:pd i (pd j (pd q H))=0
  · simp[he]
  have he':pd j (pd q H)≠0:=fun h=>he (by rw[h,map_zero])
  have he'':pd q H≠0:=fun h=>he' (by rw[h,map_zero])
  have h₀:=partial_height i he d
  have h₁:=partial_height j he' d
  have h₂:=partial_height q he'' d
  have h₃:=read_degree hp (pd i (pd j (pd q H)))
  rw[map_mul,map_natCast]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw[←map_natCast (Polynomial.C (R:=k)),Polynomial.natDegree_C]
  clear * - h₀ h₁ h₂ h₃; omega
 have hm:3*d≤altitude d H:=by
  by_contra! he
  have hz (i j q:Coord):pd i (pd j (pd q H))=0:=by
   by_contra hv
   have h₁:pd j (pd q H)≠0:=fun h=>hv (by rw[h,map_zero])
   have h₂:pd q H≠0:=fun h=>h₁ (by rw[h,map_zero])
   have:=partial_height i hv d
   have ha:=partial_height j h₁ d
   have hb:=partial_height q h₂ d
   omega
  exact hn (by simp only[crest,hz,mul_zero,add_zero,neg_zero,map_zero])
 apply(Nat.le_sub_iff_add_le hm).mp
 rw[crest,map_neg,Polynomial.natDegree_neg,map_add,map_add]
 exact(Polynomial.natDegree_add_le ..).trans (max_le
  ((Polynomial.natDegree_add_le ..).trans (max_le
   (by simpa only[Nat.cast_ofNat] using term 2 2 2 8)
   (by simpa only[Nat.cast_ofNat] using term 1 2 3 72)))
  (by simpa only[Nat.cast_ofNat] using term 0 3 3 108))
end Triple
end Aster71.Contact
end
end TripleCost
section TripleReserve
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple
theorem Trace.crest_reserve(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)(hn:crest H≠0)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))(M:ℕ)(hM:M≤8):
  (M-2)*178286+3*(131071+D.natDegree) ≤
   (∑i,(M-μ i))+altitude (131071+D.natDegree) H:=by
 obtain⟨hb,hw⟩:=flat_crest hu.le (hh.toAtom.degree g.seed)
 have hd:¬ H∣crest H:=by
  intro h
  have:=Raw.index_factor hn h
  omega
 obtain⟨table⟩:=g.table
 have hex:∃z∈fam.labels,eval (state ((fam.g z).map ρ)) (crest H)≠0:=by
  by_contra! he
  exact hh.high.not_ge (regular_section hh.toRich table.toSetup
   (full_box.mpr ⟨hb,hw.trans (by decide:0≤109)⟩) hd (fun z hz _ _=>he z hz)).le
 obtain⟨z,hz,hne⟩:=hex
 obtain⟨J,hc,hs⟩:=chosen ρ fam hz
 have hdeg:=crest_height ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) hne
 have hr:=roots_bound (J:=J) (μ:=fun i=>min (μ i) 8-2) (grid_inj ρ) hne
  (fun i hi=>read_order (hs i hi) (crest_drop hu.le (hp i).divides))
 have hsum:(M-2)*178286≤(∑i∈J,(M-μ i)) + ∑i∈J,(min (μ i) 8-2):=by
  rw[←hc,mul_comm (M-2),←smul_eq_mul,←sum_const,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by clear * - hM; omega)
 have hfull:=sum_le_univ_sum_of_nonneg (s:=J) (f:=fun i=>M-μ i) (fun _=>Nat.zero_le _)
 refine(Nat.add_le_add_right hsum _).trans ?_
 rw[Nat.add_assoc]
 exact Nat.add_le_add hfull ((Nat.add_le_add_right hr _).trans hdeg)
end Aster71.Swell
end
end TripleReserve
end
section
set_option maxHeartbeats 420000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
-- TripleHigh
section
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
theorem twice_ne(ht:Clipped.endWeight H=2):
  pd 3 (pd 3 H)≠0:=by
 rw[Clipped.endWeight_eq] at ht
 have hx:∃x∈H.support,1<x 3:=by
  by_contra! h
  have:=(degreeOf_le_iff.mpr h:H.degreeOf 3≤1)
  omega
 obtain⟨x,hx,h⟩:=hx
 have h₂:=(le_degreeOf_of_mem_support 3 hx).trans ht.le
 obtain⟨y,rfl⟩:=lower_term (show 0<x 3 by omega)
 simp only[Finsupp.add_apply,Finsupp.single_eq_same] at h h₂
 obtain⟨z,rfl⟩:=lower_term (show 0<y 3 by omega)
 simp only[Finsupp.add_apply,Finsupp.single_eq_same] at h₂
 have hz:z 3=0:=by omega
 intro he
 have hzero:=congrArg (fun f:Form k=>f.coeff z) he
 have hunit:(1:Polynomial k)+1≠0:=by
  have h₀:(2:k)≠0:=by
   exact_mod_cast (CharP.cast_eq_zero_iff k 2130706433 2).not.mpr Dp
  rw[one_add_one_eq_two,←map_ofNat (Polynomial.C (R:=k))]
  exact Polynomial.C_ne_zero.mpr h₀
 simp only[coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,hz,zero_add,Nat.cast_one,
  Nat.cast_zero,mul_one] at hzero
 exact mul_ne_zero (mem_support_iff.mp hx) hunit hzero
theorem twice_height(hn:pd 3 (pd 3 H)≠0)(d:ℕ):
  altitude d (pd 3 (pd 3 H))+2*d≤altitude d H:=by
 have hn':pd 3 H≠0:=fun he=>hn (by rw[he,map_zero])
 have:=partial_height 3 hn d
 have:=partial_height 3 hn' d
 omega
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
end Triple
end Aster71.Contact
end
end
-- QuadLow
section
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
end Triple
end Aster71.Contact
end
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv
end Aster71.Swell
end
end
end
-- TripleFloor
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
theorem floor6w(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hm:7≤ m)  :
  lineX α^2∣tube α β (iter 0 4 (pd 3 (pd 3 H))):=by
 obtain⟨b22,e22⟩:=row22 (n:=4) ho h (by omega)
 obtain⟨b23,e23⟩:=row23 (n:=4) ho h (by omega)
 simp only[pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
  iter_one 1,Nat.cast_zero,zero_mul,show Nat.choose 4 0=1 by decide,
  show Nat.choose 4 2=6 by decide,
  show Nat.choose 4 3=4 by decide,
  show Nat.choose 4 5=0 by decide,
  show Nat.choose 4 6=0 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e22 e23
 apply strip_unit (small_unit (n:=36) Dp Dp)
 rw[Nat.cast_ofNat]
 refine⟨1*b22+(-2)*b23,?_⟩
 linear_combination 1*e22+(-2)*e23
theorem floor7t(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hm:7≤ m)(hz:crest H=0):
  lineX α^2∣tube α β (iter 0 5 (pd 3 (pd 3 H))):=by
 obtain⟨b,e⟩:=rowbase (n:=7) ho h (by omega)
 obtain⟨b1,e1⟩:=row1 (n:=6) ho h (by omega)
 obtain⟨b2,e2⟩:=row2 (n:=6) ho h (by omega)
 obtain⟨b111,e111⟩:=row111 (n:=4) ho h (by omega)
 obtain⟨b12,e12⟩:=row12 (n:=5) ho h (by omega)
 obtain⟨b3,e3⟩:=row3 (n:=6) ho h (by omega)
 obtain⟨b112,e112⟩:=row112 (n:=4) ho h (by omega)
 obtain⟨b22,e22⟩:=row22 (n:=5) ho h (by omega)
 obtain⟨b13,e13⟩:=row13 (n:=5) ho h (by omega)
 rw[crest,neg_eq_zero] at hz
 have ecrest:=congrArg (fun P:Form k=>tube α β (iter 0 4 P)) hz
 simp only[iter_plus,iter_scalar,iter_null,map_zero,map_add,map_mul,map_ofNat,←iter_next 0,
  Nat.reduceAdd] at ecrest
 simp only[pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
  iter_one 1,Nat.cast_zero,zero_mul,show Nat.choose 4 1=4 by decide,
  show Nat.choose 4 2=6 by decide,
  show Nat.choose 4 3=4 by decide,
  show Nat.choose 4 4=1 by decide,
  show Nat.choose 4 5=0 by decide,
  show Nat.choose 4 6=0 by decide,
  show Nat.choose 5 1=5 by decide,
  show Nat.choose 5 2=10 by decide,
  show Nat.choose 5 3=10 by decide,
  show Nat.choose 5 4=5 by decide,
  show Nat.choose 5 5=1 by decide,
  show Nat.choose 5 6=0 by decide,
  show Nat.choose 6 2=15 by decide,
  show Nat.choose 6 3=20 by decide,
  show Nat.choose 6 4=15 by decide,
  show Nat.choose 6 5=6 by decide,
  show Nat.choose 6 6=1 by decide,
  show Nat.choose 7 5=21 by decide,
  show Nat.choose 7 6=7 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e1 e2 e111 e12 e3 e112 e22 e13
 apply strip_unit (small_unit (n:=2268) Dp Dp)
 rw[Nat.cast_ofNat]
 refine⟨2*b+(-21)*b1+(-42)*b2+35*b111+210*b12+49*b3+(-105)*b112+(-42)*b22+(-126)*b13,?_⟩
 linear_combination 2*e+(-21)*e1+(-42)*e2+35*e111+210*e12+49*e3+(-105)*e112+(-42)*e22+(-126)*e13+35*ecrest
theorem floor7w(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hm:8≤ m)  :
  lineX α^2∣tube α β (iter 0 5 (pd 3 (pd 3 H))):=by
 obtain⟨b,e⟩:=rowbase (n:=7) ho h (by omega)
 obtain⟨b3,e3⟩:=row3 (n:=6) ho h (by omega)
 obtain⟨b22,e22⟩:=row22 (n:=5) ho h (by omega)
 obtain⟨b23,e23⟩:=row23 (n:=5) ho h (by omega)
 simp only[pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
  iter_one 1,Nat.cast_zero,zero_mul,show Nat.choose 5 0=1 by decide,
  show Nat.choose 5 2=10 by decide,
  show Nat.choose 5 3=10 by decide,
  show Nat.choose 5 5=1 by decide,
  show Nat.choose 5 6=0 by decide,
  show Nat.choose 6 5=6 by decide,
  show Nat.choose 6 6=1 by decide,
  show Nat.choose 7 5=21 by decide,
  show Nat.choose 7 6=7 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e3 e22 e23
 apply strip_unit (small_unit (n:=756) Dp Dp)
 rw[Nat.cast_ofNat]
 refine⟨(-1)*b+7*b3+21*b22+(-42)*b23,?_⟩
 linear_combination (-1)*e+7*e3+21*e22+(-42)*e23
theorem floor8t(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hm:8≤ m)(hz:crest H=0):
  lineX α^2∣tube α β (iter 0 6 (pd 3 (pd 3 H))):=by
 obtain⟨b,e⟩:=rowbase (n:=8) ho h (by omega)
 obtain⟨b1,e1⟩:=row1 (n:=7) ho h (by omega)
 obtain⟨b2,e2⟩:=row2 (n:=7) ho h (by omega)
 obtain⟨b111,e111⟩:=row111 (n:=5) ho h (by omega)
 obtain⟨b12,e12⟩:=row12 (n:=6) ho h (by omega)
 obtain⟨b3,e3⟩:=row3 (n:=7) ho h (by omega)
 obtain⟨b112,e112⟩:=row112 (n:=5) ho h (by omega)
 obtain⟨b22,e22⟩:=row22 (n:=6) ho h (by omega)
 obtain⟨b13,e13⟩:=row13 (n:=6) ho h (by omega)
 rw[crest,neg_eq_zero] at hz
 have ecrest:=congrArg (fun P:Form k=>tube α β (iter 0 5 P)) hz
 simp only[iter_plus,iter_scalar,iter_null,map_zero,map_add,map_mul,map_ofNat,←iter_next 0,
  Nat.reduceAdd] at ecrest
 simp only[pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
  iter_one 1,Nat.cast_zero,zero_mul,show Nat.choose 5 1=5 by decide,
  show Nat.choose 5 2=10 by decide,
  show Nat.choose 5 3=10 by decide,
  show Nat.choose 5 4=5 by decide,
  show Nat.choose 5 5=1 by decide,
  show Nat.choose 5 6=0 by decide,
  show Nat.choose 6 1=6 by decide,
  show Nat.choose 6 2=15 by decide,
  show Nat.choose 6 3=20 by decide,
  show Nat.choose 6 4=15 by decide,
  show Nat.choose 6 5=6 by decide,
  show Nat.choose 6 6=1 by decide,
  show Nat.choose 7 2=21 by decide,
  show Nat.choose 7 3=35 by decide,
  show Nat.choose 7 4=35 by decide,
  show Nat.choose 7 5=21 by decide,
  show Nat.choose 7 6=7 by decide,
  show Nat.choose 8 5=56 by decide,
  show Nat.choose 8 6=28 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e1 e2 e111 e12 e3 e112 e22 e13
 apply strip_unit (small_unit (n:=504) Dp Dp)
 rw[Nat.cast_ofNat]
 refine⟨1*b+(-6)*b1+(-10)*b2+7*b111+42*b12+10*b3+(-21)*b112+(-7)*b22+(-21)*b13,?_⟩
 linear_combination 1*e+(-6)*e1+(-10)*e2+7*e111+42*e12+10*e3+(-21)*e112+(-7)*e22+(-21)*e13+7*ecrest
theorem crest_twice7(h:lineX α^m∣tube α β H)(hm:7≤ m)
  (ho:Raw.index H≤6)(hz:crest H=0)
  (hd:(pd 3 (pd 3 H)).totalDegree≤5):
  lineX α^2∣pd 3 (pd 3 H):=by
 have hr:Raw.index (pd 3 (pd 3 H))≤0:=index_lo 3 (index_lo 3 ho)
 refine lift_dvd (β:=β) hr hd Dp ?_
 intro j hj
 by_cases hj₁:j=5
 · rw[hj₁]
   exact floor7t ho h hm hz
 by_cases hj₂:j=4
 · rw[hj₂]
   exact floor6w ho h hm
 exact twice_low hr (partial_drop (partial_drop h)) (by clear * - hm hj hj₁ hj₂; omega)
theorem crest_twice8(h:lineX α^m∣tube α β H)(hm:8≤ m)
  (ho:Raw.index H≤6)(hz:crest H=0)
  (hd:(pd 3 (pd 3 H)).totalDegree≤6):
  lineX α^2∣pd 3 (pd 3 H):=by
 have hr:Raw.index (pd 3 (pd 3 H))≤0:=index_lo 3 (index_lo 3 ho)
 refine lift_dvd (β:=β) hr hd Dp ?_
 intro j hj
 by_cases hj₁:j=6
 · rw[hj₁]
   exact floor8t ho h hm hz
 by_cases hj₂:j=5
 · rw[hj₂]
   exact floor7w ho h hm
 exact twice_low hr (partial_drop (partial_drop h)) (by clear * - hm hj hj₁ hj₂; omega)
end Triple
end Aster71.Contact
end
end
-- TripleBudget
section
set_option maxHeartbeats 420000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem high_floor(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H=2)(hz:crest H=0)
  (hd:(pd 3 (pd 3 H)).totalDegree=n)(hl:3≤n)(hr:n≤9)(d:ℕ):
  262144+d*(n+2)≤(∑i,(n-μ i))+altitude d H:=by
 have hn:=twice_ne ht
 obtain⟨x,hx,he⟩:=(pd 3 (pd 3 H)).support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>y.degree)
 have hx':x.degree=n:=he.symm.trans hd
 let v:=fun i=>if n≤μ i then 1 else (0:ℕ)
 have hv:262144≤(∑i,(n-μ i)) + ∑i,v i:=by
  have he:262144= ∑_i:ι,(1:ℕ):=by simp[hc]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold v;split<;>omega)
 have bound:=roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _=>by
  unfold v
  split
  next hii=>
   apply line_coeff.mp _ x
   rw[pow_one]
   exact crest_flat (hp i).divides hii (by omega) (by omega) hu.le hz hd.le
  rw[pow_zero];exact one_dvd _)
 have he':=Raw.ceiling d _ x hx
 rw[hx'] at he'
 have hs:=twice_height hn d
 rw[mul_add,mul_comm d 2]
 omega
end Triple
end Aster71.Contact
end
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv
end Aster71.Swell
end
end
section
section SpotBalance
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv
theorem flat_jet_iter{F:Form k}{α β:k}(hr:Raw.index F≤0)
  (h:lineX α^m∣tube α β F)(j:ℕ):
  lineX α^(m-j)∣tube α β (iter 0 j F):=by
 induction j generalizing F m with
 | zero=>simpa only[iter_zero,Nat.sub_zero] using h
 | succ j ih=>
  have step:=partial_local 0 h
  rw[jet0,gone (i:=1) (lt_of_le_of_lt hr Dp),map_zero,add_zero] at step
  have hh:=ih (index_lo 0 hr) (cancel_line step)
  rw[Nat.sub_sub,Nat.add_comm 1] at hh
  rw[iter_next]
  exact hh
end Aster71.Swell
end
end SpotBalance
end
end
end
section
section
section SpotBalance
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv
open Bevel
variable{F G:Form k}
structure QBase(H F:Form k) (n:ℕ):Prop where
 mem:F∈box k 10 0 0
 cost:∀(P:Polynomial k) d,P.natDegree≤d→eval (state P) F≠0 →
   (eval (state P) F).natDegree+n*d≤altitude d H
structure HugeStep(H F:Form k) (n w:ℕ):Prop where
 size:F.totalDegree≤12-n
 index:Raw.index F≤w
 height:∀d,F≠0→altitude d F+n*d≤altitude d H
theorem HugeStep.start(hu:Raw.index H=6)(hb:H.totalDegree≤12):HugeStep H H 0 6:=
 ⟨hb,hu.le,fun d _=>by simp⟩
theorem HugeStep.step(h:HugeStep H F n w)(i:Coord):HugeStep H (pd i F) (n+1) (w-i.val):=by
 refine⟨(degree_step i h.size).trans (by omega),index_lo i h.index,?_⟩
 intro d hn
 have ht:=h.height d (show F≠0 from fun h=>hn (by rw[h,map_zero]))
 have:=partial_height i hn d
 rw[Nat.add_mul,one_mul];omega
theorem HugeStep.base(h:HugeStep H F (n+2) 0):QBase H F (n+2):=by
 refine⟨full_box.mpr ⟨h.size.trans (by omega),h.index⟩,?_⟩
 intro P d hp hn
 have hh:=h.height d (show F≠0 from fun h=>hn (by rw[h,map_zero]))
 exact(Nat.add_le_add_right (read_degree hp F) _).trans hh
theorem Trace.collectWide(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (hbase:QBase H F b)(hn:F≠0)(M κ n:ℕ)(hn₁:n≤M-κ)
  (drop:∀i,lineX (grid ρ i)^(min (μ i) M-κ)∣tube (grid ρ i) (word ρ fam i) F)
  (extra:∀i, ∀j≤10,lineX (grid ρ i)^(min (μ i) M-κ-n)∣tube (grid ρ i) (word ρ fam i) (iter 0 j F)):
  (M-κ)*178286+(M-κ-n)*83858+b*(131071+D.natDegree) ≤
   (∑i,(M-μ i))+altitude (131071+D.natDegree) H:=by
 obtain⟨hdn,hw⟩:=full_box.mp hbase.mem
 have hb:F.totalDegree ≤251:=by omega
 have hd:¬ H∣F:=by
  intro h
  have:=Raw.index_factor hn h
  omega
 obtain⟨table⟩:=g.table
 have hex:∃z∈fam.labels,eval (state ((fam.g z).map ρ)) F≠0:=by
  by_contra! he
  exact hh.high.not_ge (regular_section hh.toRich table.toSetup
   (full_box.mpr ⟨hb,hw.trans (by decide:0≤109)⟩) hd (fun z hz _ _=>he z hz)).le
 obtain⟨z,hz,hne⟩:=hex
 obtain⟨J,hc,hs⟩:=chosen ρ fam hz
 have hdeg:=hbase.cost ((fam.g z).map ρ) (131071+D.natDegree) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) hne
 let val:=fun i=>min (μ i) M-κ
 let v:=fun i=>if i∈J then val i else val i-n
 have hroot (i:I):localX (grid ρ i)^v i∣eval (state ((fam.g z).map ρ)) F:=by
  unfold v
  split
  next hi=>exact read_order (hs i hi) (drop i)
  have hdiv:lineX (grid ρ i)^(val i-n)∣F:=by
   refine lift_dvd (β:=word ρ fam i) hw hdn (by omega) ?_
   intro j hj
   exact extra i j hj
  obtain⟨G,hG⟩:=hdiv
  rw[hG,map_mul,map_pow,lineX,eval_C]
  exact dvd_mul_right _ _
 have hr:=(roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _=>hroot i)).trans (Nat.le_refl _)
 have hsum:(M-κ)*178286+(M-κ-n)*83858≤(∑i,(M-μ i)) + ∑i,v i:=by
  have hi:(∑_:I,(M-κ-n))=(M-κ-n)*262144:=by simp[IRSProfile.card_index,mul_comm]
  have hj:(∑i:I,if i∈J then min (M-κ) n else (0:ℕ))=min (M-κ) n *178286:=by
   rw[←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
  rw[show(M-κ)*178286+(M-κ-n)*83858=(M-κ-n)*262144+min (M-κ) n*178286 by clear * - hn₁ hi hj; omega,
   ←hi,←hj,←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by unfold v val;split<;>omega)
 refine(Nat.add_le_add_right hsum _).trans ?_
 rw[Nat.add_assoc]
 exact Nat.add_le_add_left ((Nat.add_le_add_right hr _).trans hdeg) _
end Aster71.Swell
end
end SpotBalance
end
end
end
