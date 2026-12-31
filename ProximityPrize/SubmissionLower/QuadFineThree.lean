import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionLower.QuadRegular
import Mathlib.Tactic.Push
import ProximityPrize.SubmissionLower.TwinJetFlow
import ProximityPrize.SubmissionLower.QuadPoleHead
import ProximityPrize.SubmissionLower.QuadFineAcross
import ProximityPrize.SubmissionLower.QuadCubicElim
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine
section
open FormalFlow MvPolynomial Vertical
variable {k : Type} [Field k] {P Q R S : Form k}
  {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "ι" => (RatFunc.C : k →+* RatFunc k)
local notation "ιp" => (algebraMap (Polynomial k) (RatFunc k))
local notation "Ξ" => (RatFunc.X : RatFunc k)
set_option maxHeartbeats 1550000
set_option maxRecDepth 15000
private abbrev sourceF (σ : k →+* k) (P Q : Form k) :=
  offset P Q (MvPolynomial.map σ P) (MvPolynomial.map σ Q)

private abbrev sourceG (σ : k →+* k) (P Q : Form k)
    (H : MvPolynomial (Fin 4) (Polynomial k)) :=
  twin (echo H P Q) Q (echo H (MvPolynomial.map σ P) (MvPolynomial.map σ Q)) (MvPolynomial.map σ Q)

private theorem shallow_linear_factor {K : Type} [Field K] {F : Polynomial K} {x : K}
    (hF : F≠0) (hd : F.natDegree≤1) (hx : F.eval x=0) :
    ∃ a : K, a≠0 ∧ F=Polynomial.C a*(Polynomial.X-Polynomial.C x) := by
  obtain ⟨U,hU⟩ := Polynomial.dvd_iff_isRoot.mpr hx
  have hUn : U≠0 := fun e => hF (by rw [hU,e,mul_zero])
  rw [hU,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hUn,
    Polynomial.natDegree_X_sub_C] at hd
  let a := U.coeff 0
  have ha : U=Polynomial.C a := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  exact ⟨a,fun e => hUn (ha.trans (by rw [e,map_zero])),by rw [hU,ha,mul_comm]⟩

theorem RatioAt.of_linear {K : Type} [Field K] {F G : Polynomial K} {x : K}
    (hF : F≠0) (hd : F.natDegree≤1) (hx : F.eval x=0) (hu : G.eval x≠0) (hG : G.natDegree≤6) :
    RatioAt F G x := by
  obtain ⟨a,ha,ha'⟩ := shallow_linear_factor hF hd hx
  refine ⟨hF,hx,⟨Polynomial.C a⁻¹ * G,?_⟩,hu,hG⟩
  rw [ha',mul_assoc,mul_left_comm (Polynomial.C a) _ _,←mul_assoc (Polynomial.C a) _ G,
    ←map_mul,mul_inv_cancel₀ ha,map_one,one_mul]

private theorem velocity_side_width (F : Form k) : degreeOf 2 (Rank.side F)≤degreeOf 2 F+1 := by
  refine (degreeOf_add_le ..).trans (max_le ((PoleChart.partial_degree 2 0 F).trans (Nat.le_succ _))
    ((degreeOf_mul_le ..).trans ?_))
  rw [degreeOf_X_self,add_comm 1]
  exact Nat.add_le_add_right (PoleChart.partial_degree 2 1 F) _

theorem term_width (hw : weightedTotalDegree Fin.val H≤7) {i j n : ℕ}
    (h : 7≤n+2*i+3*j) : degreeOf 2 (part H i j)≤n := by
  by_cases h₀ : part H i j=0
  · simp [h₀]
  · have := part_degree hw h₀
    omega

theorem echo_width (hw : weightedTotalDegree Fin.val H≤7)
    (hp : degreeOf 2 P≤2) (hq : degreeOf 2 Q=0) : degreeOf 2 (echo H P Q)≤5 := by
  have h₁ : degreeOf 2 (Q*Rank.side P)≤3 :=
    (degreeOf_mul_le ..).trans ((Nat.add_le_add_right hq.le _).trans (by
      have := velocity_side_width P; omega))
  have h₂ : degreeOf 2 (P*pderiv 2 P)≤4 :=
    (degreeOf_mul_le ..).trans ((Nat.add_le_add_left (PoleChart.partial_degree 2 2 P) _).trans (by omega))
  have h₃ : degreeOf 2 (P*Rank.side Q)≤3 :=
    (degreeOf_mul_le ..).trans ((Nat.add_le_add_left (velocity_side_width Q) _).trans (by omega))
  have hu : degreeOf 2 (pulse P Q)≤4 :=
    (degreeOf_sub_le ..).trans (max_le ((degreeOf_add_le ..).trans (max_le (h₁.trans (by decide)) h₂)) (h₃.trans (by decide)))
  have hE := term_width hw (by decide : 7≤1+2*0+3*2)
  have hA := term_width hw (by decide : 7≤0+2*2+3*1)
  have hB := term_width hw (by decide : 7≤2+2*1+3*1)
  have hC := term_width hw (by decide : 7≤4+2*0+3*1)
  have htwo : degreeOf 2 (2:Form k)=0 := by
    rw [show (2:Form k)=MvPolynomial.C (2:k) by exact (map_natCast MvPolynomial.C 2).symm,degreeOf_C]
  unfold echo
  refine (degreeOf_add_le ..).trans (max_le ((degreeOf_add_le ..).trans (max_le
    ((degreeOf_add_le ..).trans (max_le ?_ ?_)) ?_)) ?_)
  · exact (degreeOf_mul_le ..).trans ((Nat.add_le_add_right (degreeOf_mul_le ..) _).trans (by omega))
  · exact (degreeOf_mul_le ..).trans ((Nat.add_le_add_left (degreeOf_pow_le ..) _).trans (by omega))
  · exact (degreeOf_mul_le ..).trans ((Nat.add_le_add_right (degreeOf_mul_le ..) _).trans (by omega))
  · exact (degreeOf_mul_le ..).trans ((Nat.add_le_add_left (degreeOf_pow_le ..) _).trans (by omega))

private theorem pulse_sample {g : Polynomial k} {z : k}
    (he : sample z g Q * g.derivative.derivative = sample z g P)
    (hq : sample z g Q≠0) (hqd : degreeOf 2 Q=0) :
    sample z g (pulse P Q)=sample z g Q^2*g.derivative.derivative.derivative := by
  have hDQ : pderiv 2 Q=0 :=
    pderiv_eq_zero_of_notMem_vars fun e => mem_vars_iff_degreeOf_ne_zero.mp e hqd
  have hsp : Line.speed P Q=Q*pulse P Q := by
    simp only [Line.speed,flow,pulse,Rank.side,hDQ,mul_zero,add_zero]
    ring
  have hh := Line.speed_sample he
  rw [hsp,map_mul] at hh
  apply mul_left_cancel₀ hq
  exact hh.trans (by ring)

private theorem echo_sample {g : Polynomial k} {z : k}
    (hw : weightedTotalDegree Fin.val H≤7)
    (he : sample z g Q*g.derivative.derivative=sample z g P)
    (hq : sample z g Q≠0) (hqd : degreeOf 2 Q=0) :
    sample z g (echo H P Q)=sample z g Q^2*MvPolynomial.eval
      ![g,g.derivative,g.derivative.derivative,g.derivative.derivative.derivative] (pderiv 3 H) := by
  have hE := Line.p3 hw (sample z g) g.derivative.derivative g.derivative.derivative.derivative
  rw [Line.image_sample] at hE
  rw [hE]
  simp only [echo,map_mul,map_add,map_pow,map_ofNat,pulse_sample he hq hqd,←he]
  ring

private theorem velocity_maps (g : Polynomial k) (z t : k) (σ : k →+* k) :
    let f := (ιp).comp (run g z t)
    let L := curve ι Ξ (ιp g) 0 (ι z)
    let R := curve ι Ξ (ιp g) 0 (ι t)
    ((sourceF σ P Q).map f = L P*R (MvPolynomial.map σ Q)-R (MvPolynomial.map σ P)*L Q) ∧
    ((sourceG σ P Q H).map f =
      L (echo H P Q)*R (MvPolynomial.map σ Q)^2+R (echo H (MvPolynomial.map σ P) (MvPolynomial.map σ Q))*L Q^2) := by
  have hl (A : Form k) := (map_pack g z t A).1
  have hr (A : Form k) := (map_pack g z t A).2
  exact ⟨by simp only [sourceF,offset,Polynomial.map_sub,Polynomial.map_mul,hl,hr],
    by simp only [sourceG,twin,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,hl,hr]⟩

theorem physical_shape [CharP k 2130706433]
    (σ : k →+* k) (g : Polynomial k) (z : k)
    (hw : weightedTotalDegree Fin.val H≤7) (hp : degreeOf 2 P≤2) (hqv : degreeOf 2 Q=0)
    (he : sample z g Q*g.derivative.derivative=sample z g P)
    (he' : sample (σ z) g (MvPolynomial.map σ Q)*g.derivative.derivative=
      sample (σ z) g (MvPolynomial.map σ P))
    (hq : sample z g Q≠0) (hq' : sample (σ z) g (MvPolynomial.map σ Q)≠0)
    (hn : MvPolynomial.eval ![g,g.derivative,g.derivative.derivative,g.derivative.derivative.derivative]
      (pderiv 3 H) ≠ 0) :
    let f := (ιp).comp (run g z (σ z))
    (((sourceF σ P Q).map f).eval (ιp g.derivative)=0) ∧
      (((sourceG σ P Q H).map f).eval (ιp g.derivative)≠0) ∧
      ((sourceG σ P Q H).map f).natDegree≤6 := by
  dsimp only
  let R := MvPolynomial.map σ P
  let S := MvPolynomial.map σ Q
  have hSv : degreeOf 2 S=0 := (mapped_width σ 2 Q).trans hqv
  have hRv : degreeOf 2 R≤2 := (mapped_width σ 2 P).le.trans hp
  obtain ⟨hF,hG⟩ := velocity_maps (P:=P) (Q:=Q) (H:=H) g z (σ z) σ
  have hs (t : k) (A : Form k) : (curve ι Ξ (ιp g) 0 (ι t) A).eval (ιp g.derivative) =
      ιp (sample t g A) := by
    simpa only [sub_zero] using at_sample g 0 t A
  have hz := congrArg (ιp) (show sample z g P*sample (σ z) g S - sample (σ z) g R*sample z g Q=0 by
    rw [←he,←he'];ring)
  have ht : (2 : RatFunc k) ≠ 0 := by
    letI : CharP (RatFunc k) 2130706433 := charP_of_injective_ringHom (ι).injective _
    simpa using (mt (CharP.cast_eq_zero_iff (RatFunc k) 2130706433 2).mp (by decide))
  refine ⟨?_,?_,?_⟩
  · rw [hF,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,hs,hs,hs,hs]
    simpa only [map_sub,map_mul,map_zero] using hz
  · rw [hG,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_pow,hs,hs,hs,hs,
      echo_sample hw he hq hqv,echo_sample hw he' hq' hSv]
    let hval := MvPolynomial.eval
      ![g,g.derivative,g.derivative.derivative,g.derivative.derivative.derivative] (pderiv 3 H)
    have hl : ιp (sample z g Q)≠0 := fun e => hq ((RatFunc.algebraMap_injective k) (e.trans (map_zero _).symm))
    have hr : ιp (sample (σ z) g S)≠0 := fun e => hq' ((RatFunc.algebraMap_injective k) (e.trans (map_zero _).symm))
    have hval' : ιp hval≠0 := fun e => hn ((RatFunc.algebraMap_injective k) (e.trans (map_zero _).symm))
    simp only [map_mul,map_pow]
    have heq : (ιp (sample z g Q))^2*ιp hval*(ιp (sample (σ z) g S))^2 +
      (ιp (sample (σ z) g S))^2*ιp hval*(ιp (sample z g Q))^2 =
      2*ιp hval*(ιp (sample z g Q))^2*(ιp (sample (σ z) g S))^2 := by ring
    change _ ≠ 0
    rw [heq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ht hval') (pow_ne_zero _ hl)) (pow_ne_zero _ hr)
  · rw [hG]
    have hE := (curve_width ι Ξ (ιp g) 0 (ι z) (echo H P Q)).trans (echo_width hw hp hqv)
    have hE' := (curve_width ι Ξ (ιp g) 0 (ι (σ z)) (echo H R S)).trans (echo_width hw hRv hSv)
    have h₀ := (curve_width ι Ξ (ιp g) 0 (ι z) Q).trans_eq hqv
    have h₁ := (curve_width ι Ξ (ιp g) 0 (ι (σ z)) S).trans_eq hSv
    dsimp only [R,S] at hE' h₁
    refine (Polynomial.natDegree_add_le ..).trans (max_le ((Polynomial.natDegree_mul_le ..).trans ?_)
      ((Polynomial.natDegree_mul_le ..).trans ?_))
    · rw [Polynomial.natDegree_pow]; omega
    · rw [Polynomial.natDegree_pow]; omega



end
section
open FormalFlow MvPolynomial Vertical Aster71.Plane.Quad
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433]
  {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "ι" => (RatFunc.C : k →+* RatFunc k)
local notation "ιp" => (algebraMap (Polynomial k) (RatFunc k))
local notation "Ξ" => (RatFunc.X : RatFunc k)
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
private theorem same_of_zero_offset (σ : k →+* k) {g : Polynomial k} {z : k}
    (h : FormalFlow P Q H) (h' : FormalFlow (MvPolynomial.map σ P) (MvPolynomial.map σ Q) H)
    (hw : weightedTotalDegree Fin.val H≤7) (hPy : degreeOf 1 P≤85) (hQy : degreeOf 1 Q≤85)
    (he : sample z g Q*g.derivative.derivative=sample z g P)
    (hq : sample z g Q≠0) (hq' : sample (σ z) g (MvPolynomial.map σ Q)≠0)
    (hn : MvPolynomial.eval ![g,g.derivative,g.derivative.derivative,g.derivative.derivative.derivative]
      (pderiv 3 H) ≠ 0)
    (hzero : ((physicalF σ P Q).map ((ιp).comp (run g z (σ z))))=0) :
    Label.Same P Q (MvPolynomial.map σ P) (MvPolynomial.map σ Q) z (σ z) := by
  let R := MvPolynomial.map σ P
  let S := MvPolynomial.map σ Q
  have hy : ∀ F∈({P,Q,R,S}:Set (Form k)), degreeOf 1 F≤85 := by
    intro F hF
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hF
    rcases hF with e|e|e|e
    · exact e.symm ▸ hPy
    · exact e.symm ▸ hQy
    · exact e.symm ▸ (mapped_width σ 1 P).le.trans hPy
    · exact e.symm ▸ (mapped_width σ 1 Q).le.trans hQy
  apply line_identity h h' hw hy g z (σ z) he hq hq' hn
  intro v
  have hl (A : Form k) := (map_pack g z (σ z) A).1
  have hr (A : Form k) := (map_pack g z (σ z) A).2
  simp only [physicalF,offset,Polynomial.map_sub,Polynomial.map_mul,hl,hr] at hzero
  have hval := congrArg (Polynomial.eval (ιp v)) hzero
  have heval (t : k) (A : Form k) : (curve ι Ξ (ιp g) 0 (ι t) A).eval (ιp v) =
      ιp (eval₂Hom Polynomial.C ![Polynomial.X,g,v,Polynomial.C t] A) := by
    simpa only [sub_zero] using curve_at g v 0 t A
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_zero,heval,←map_sub,←map_mul] at hval
  apply sub_eq_zero.mp
  exact (RatFunc.algebraMap_injective k) (hval.trans (map_zero _).symm)

theorem shallow_regular
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hp : degreeOf 2 P≤2) (hq : degreeOf 2 Q=0) (hQ : Q≠0)
    (hPy : degreeOf 1 P≤85) (hQy : degreeOf 1 Q≤85)
    (hPz : degreeOf 3 P≤359) (hQz : degreeOf 3 Q≤359)
    (hprep : Dense.Prepared P Q)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (Λ : Finset k) (g : k → Polynomial k) (hg : Set.InjOn g ↑Λ)
    (hfix : ∀ z∈Λ, (g z).map σ=g z)
    (he : ∀ z∈Λ, sample z (g z) Q * (g z).derivative.derivative = sample z (g z) P)
    (hn : ∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
          (g z).derivative.derivative.derivative] (pderiv 3 H) ≠ 0)
    :
    ∃ Γ ⊆ Λ, Λ.card≤Γ.card+66000000000000 ∧ ∀ z∈Γ,
      let φ := (ιp).comp (run (g z) z (σ z))
      sample z (g z) Q≠0 ∧ (physicalF σ P Q).map φ≠0 ∧
      ((physicalF σ P Q).map φ).eval (ιp (g z).derivative)=0 ∧
      ((physicalG σ P Q H).map φ).eval (ιp (g z).derivative)≠0 ∧
      ((physicalG σ P Q H).map φ).natDegree≤6 := by
  classical
  let bad (z : k) := sample z (g z) Q=0
  let φ (z : k) := (ιp).comp (run (g z) z (σ z))
  let same (z : k) := (physicalF σ P Q).map (φ z)=0
  let A := Λ.filter bad
  let B := Λ.filter (fun z => ¬bad z)
  let C := B.filter same
  let Γ := B.filter (fun z => ¬same z)
  have hA : A⊆Λ := Finset.filter_subset _ _
  have hB : B⊆Λ := Finset.filter_subset _ _
  have hΓ : Γ⊆Λ := (Finset.filter_subset _ _).trans hB
  have hzero := label_zero_bound hq hQ hQy hQz σ hσ A g (hg.mono (Finset.coe_subset.mpr hA))
    (fun z hz => hfix z (hA hz)) (fun z hz => (Finset.mem_filter.mp hz).2)
  let R := MvPolynomial.map σ P
  let S := MvPolynomial.map σ Q
  have hflow : FormalFlow R S H := h.conjugate σ hσ ha
  have hmaps (z : k) (hz : z∈Λ) (F : Form k) :
      sample (σ z) (g z) (MvPolynomial.map σ F) = (sample z (g z) F).map σ := by
    have hf := sample_map σ z (g z) F
    rwa [hfix z hz] at hf
  have hQ' : S≠0 := (map_ne_zero_iff _ (MvPolynomial.map_injective σ σ.injective)).mpr hQ
  have hqs (z : k) (hz : z∈B) : sample (σ z) (g z) S≠0 := by
    have hqr : sample z (g z) Q≠0 := (Finset.mem_filter.mp hz).2
    change sample (σ z) (g z) (MvPolynomial.map σ Q)≠0
    rw [hmaps z (hB hz)]
    exact (map_ne_zero_iff (Polynomial.mapRingHom σ) (Polynomial.map_injective σ σ.injective)).mpr hqr
  have hsame (z : k) (hz : z∈C) : Label.Same P Q R S z (σ z) := by
    have ⟨hz₁,hz₂⟩ := Finset.mem_filter.mp hz
    have hqr : sample z (g z) Q≠0 := (Finset.mem_filter.mp hz₁).2
    exact same_of_zero_offset σ h hflow hw hPy hQy (he z (hB hz₁)) hqr (hqs z hz₁) (hn z (hB hz₁)) hz₂
  have hc := Label.distinct P Q R S σ hσ hprep hQ' hPz hQz
    ((mapped_width σ 3 P).le.trans hPz) ((mapped_width σ 3 Q).le.trans hQz) C hsame
  have hsum₁ : A.card+B.card=Λ.card := Finset.card_filter_add_card_filter_not ..
  have hsum₂ : C.card+Γ.card=B.card := Finset.card_filter_add_card_filter_not ..
  have hh : Λ.card≤Γ.card+66000000000000 := by
    calc
      Λ.card = Γ.card+(A.card+C.card) := by rw [←hsum₁,←hsum₂]; omega
      _ ≤ Γ.card+66000000000000 := Nat.add_le_add_left ((Nat.add_le_add hzero hc).trans (by decide)) _
  refine ⟨Γ,hΓ,hh,?_⟩
  intro z hz
  obtain ⟨hz₀,hz₁⟩ := Finset.mem_filter.mp hz
  have hs : sample z (g z) Q≠0 := (Finset.mem_filter.mp hz₀).2
  have he' : sample (σ z) (g z) S*(g z).derivative.derivative=sample (σ z) (g z) R := by
    have hf := congrArg (Polynomial.map σ) (he z (hB hz₀))
    change sample (σ z) (g z) (MvPolynomial.map σ Q)*_=sample (σ z) (g z) (MvPolynomial.map σ P)
    rw [hmaps z (hB hz₀),hmaps z (hB hz₀)]
    simpa only [Polynomial.map_mul,←Polynomial.derivative_map,hfix z (hB hz₀)] using hf
  obtain ⟨h₁,h₂,h₃⟩ := physical_shape σ (g z) z hw hp hq (he z (hB hz₀)) he'
    hs (hqs z hz₀) (hn z (hB hz₀))
  exact ⟨hs,hz₁,h₁,h₂,h₃⟩

/-- A linear polynomial slope, or a quadratic one with only linear
cross-differences on the regular paths, feeds the same first-order tables. -/
theorem shallow_first
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hp : degreeOf 2 P≤2) (hq : degreeOf 2 Q=0) (hQ : Q≠0)
    (hPy : degreeOf 1 P≤85) (hQy : degreeOf 1 Q≤85)
    (hPz : degreeOf 3 P≤359) (hQz : degreeOf 3 Q≤359)
    (hprep : Dense.Prepared P Q)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (Λ : Finset k) (g : k → Polynomial k) (hg : Set.InjOn g ↑Λ)
    (hfix : ∀ z∈Λ, (g z).map σ=g z)
    (he : ∀ z∈Λ, sample z (g z) Q * (g z).derivative.derivative = sample z (g z) P)
    (hn : ∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
          (g z).derivative.derivative.derivative] (pderiv 3 H) ≠ 0)
    (hlinear : ∀ z∈Λ, sample z (g z) Q≠0 →
      ((physicalF σ P Q).map ((ιp).comp (run (g z) z (σ z)))).natDegree≤1) :
    ∃ Γ ⊆ Λ, Λ.card≤Γ.card+66000000000000 ∧
      ∃ v : k, ∀ z∈Γ, Solves (g z) z (σ z) (published σ P Q H v) := by
  obtain ⟨Γ,hΓ,hh,htests⟩ :=
    shallow_regular h hw hp hq hQ hPy hQy hPz hQz hprep σ hσ ha Λ g hg hfix he hn
  let φ (z : k) := (ιp).comp (run (g z) z (σ z))
  obtain ⟨v,hv⟩ := rPair_extract Γ ι φ (fun z => ιp (g z).derivative)
    (physicalF σ P Q) (physicalG σ P Q H) (by
      intro z _ b
      simp [φ,run,RatFunc.algebraMap_C]) (by
      intro z hz
      obtain ⟨hq,hn,h₁,h₂,h₃⟩ := htests z hz
      have hR := RatioAt.of_linear hn (hlinear z (hΓ hz) hq) h₁ h₂ h₃
      exact ⟨hR.offset,hR.center,hR.divide,hR.unit,hR.cap⟩)
  refine ⟨Γ,hΓ,hh,v,?_⟩
  intro z hz
  obtain ⟨hN,hV⟩ := hv z hz
  constructor
  · intro hz₀
    apply hN
    change ιp (run (g z) z (σ z) (published σ P Q H v).2)=0
    rw [hz₀,map_zero]
  · apply RatFunc.algebraMap_injective k
    rw [mul_comm,map_mul]
    exact hV.symm

end
end Aster71.Plane.QuadTaylor.Singular.Fine
end
set_option maxHeartbeats 620000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
namespace Fine
open FormalFlow Polynomial Vertical

variable {k K : Type} [Field k] [Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {P Q : Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)

local notation "F₀" => RatFunc k
local notation "ι" => (RatFunc.C : k →+* F₀)
local notation "ιp" => (algebraMap (Polynomial k) F₀)
local notation "Ξ" => (RatFunc.X : F₀)


section
open MvPolynomial

private theorem down (i j : Fin 4) (P : Form k) :
    degreeOf i (pderiv j P) ≤ degreeOf i P := by
  refine degreeOf_le_iff.mpr fun m hm => ?_
  have h := MvPolynomial.mem_support_iff.mp hm
  rw [coeff_pderiv] at h
  have hh := monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul h))
  rw [Finsupp.add_apply] at hh
  exact (Nat.le_add_right ..).trans hh

private theorem up [CharP k 2130706433] (h : degreeOf 2 P ≤ 30)
    (hd : degreeOf 2 (pderiv 2 P) ≤ 2) : degreeOf 2 P ≤ 3 := by
  refine degreeOf_le_iff.mpr fun m hm => ?_
  by_contra! hn
  let n := m - Finsupp.single 2 1
  have hn' : n + Finsupp.single 2 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have eq : m 2 = n 2 + 1 := by
    simpa only [Finsupp.add_apply,Finsupp.single_eq_same] using
      congrArg (fun f : Fin 4 →₀ ℕ => f 2) hn'.symm
  have nh : n ∈ (pderiv 2 P).support := by
    rw [MvPolynomial.mem_support_iff,coeff_pderiv,hn',←Nat.cast_add_one,←eq]
    refine mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) ?_
    rw [Ne,CharP.cast_eq_zero_iff k 2130706433]
    have := (monomial_le_degreeOf 2 hm).trans h
    intro hd'
    have := Nat.le_of_dvd (show 0<m 2 by omega) hd'
    omega
  have := (monomial_le_degreeOf 2 nh).trans hd
  omega

end

theorem Contest.vThree {θ : k →+* K} {ξ y s x : K} {σ : k →+* k} {τ : K →+* K}
    (c : Contest θ ξ y s x σ τ P Q H) :
    (curve θ ξ y 0 s P).natDegree≤3 := by
  obtain ⟨ha,hb,hsize⟩ := c.f.order
  have hp : c.p.point.N.natDegree≤3 := by
    rw [c.f.left.2.1]
    exact (natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans
      (max_le (c.r.dw.trans (by decide)) (by omega))) (by omega))
  let m := coef H (curve θ ξ y 0 0)
  have hne0 : m.e ≠0 := by
    intro h
    apply c.he
    have heq : curve θ ξ y 0 s (part H 2 1)=0 := by rw [curve_part θ ξ y 0 s 0]; exact h
    rw [←add_zero c.v,←curve_eval,heq,eval_zero]
  change (m.e^2*(C c.α⁻¹*curve θ ξ y 0 s P)).natDegree ≤ 3 at hp
  rw [←mul_assoc] at hp
  have hhot : m.e^2*C c.α⁻¹ ≠0 := mul_ne_zero (pow_ne_zero 2 hne0) (C_ne_zero.mpr (inv_ne_zero c.p.nq))
  by_cases h:curve θ ξ y 0 s P=0
  · simp [h]
  rw [natDegree_mul hhot h] at hp
  omega
theorem Setup.vThree [Infinite k] [CharP k 2130706433]
    (h : Setup P Q H) (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (ha₀ : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (Λ : Finset k) (g : k → Polynomial k)
    (hg : Set.InjOn g ↑Λ) (hfix : ∀ z∈Λ, (g z).map σ=g z)
    (he : ∀ z∈Λ, sample z (g z) Q * (g z).derivative.derivative = sample z (g z) P)
    (hn : ∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
          (g z).derivative.derivative.derivative] (pderiv 3 H) ≠ 0) :
    1800000000000000 < Λ.card → degreeOf 2 P ≤ 3 := by
  intro hl
  obtain ⟨ha,hb,hc⟩ := sensor_bounds (pderiv 2 P)
    ((down 1 2 _).trans h.py) ((down 2 2 _).trans h.pdeg) ((down 3 2 _).trans h.pz)
  have hsen : Shield (sensor (pderiv 2 P)) := ⟨ha,hc,hb⟩
  obtain ⟨Γ,_,hs,hg'⟩ := h.many hsen σ hσ ha₀ Λ g hg hfix he hn
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < Γ.card by omega)
  obtain ⟨c,hc'⟩ := hg' z hz
  refine up h.pdeg (sensor_grade hc' ?_)
  rw [curve_diff]
  exact (natDegree_derivative_le _).trans (Nat.sub_le_iff_le_add.mpr c.vThree)

end Fine

end Aster71.Plane.QuadTaylor.Singular
end
