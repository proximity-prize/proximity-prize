import ProximityPrize.SubmissionLower.Dues
import ProximityPrize.SubmissionLower.Arc119
set_option linter.all false
set_option Elab.async false

section AgMerge_BevelRows
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Banner
open Finset Module MvPolynomial Raw
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}

variable {π : Labels k →ₗ[k] Labels k}

variable {j : ℕ} {α β : k}
theorem local_bound [CharP k 2130706433] (h : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hH : j ≤ H.totalDegree+Raw.index H) (hp : Precision α β H j) (d n : ℕ) :
    finrank k ((physical k a w w d n).map
      (modTest H α β (a-H.totalDegree) (w-Raw.index H) (m-e*j))) ≤ δ := by
  obtain ⟨t,ht,hb⟩ := h.high
  have hh := modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
    h.size h.width hp hb (show m-e*j-j ≤ t by omega)
    (physical k a w w d n) phys_le
  have hl := h.localFee j hH
  rw [Nat.succ_mul,←Nat.sub_sub] at hl
  exact Nat.le_of_add_le_add_right (hh.trans hl)

variable [Fintype ι]
theorem pair_reserve [CharP k 2130706433] (h : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hH : ∀ i,μ i ≤ H.totalDegree+Raw.index H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    columns a w w d n ≤ 262144*δ+finrank k (reserve pin msg (fun i => m-e*μ i) H a w d n) := by
  let f (i : ι) := modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
  let T (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadow H (pin i) (msg i)
    (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
  let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
  let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
  have ht := simultaneous (V:=physical k a w w d n)
    (W:=reserve pin msg (fun i => m-e*μ i) H a w d n) (P:=T) f (by
      intro F hF hh
      refine in_reserve.mpr ⟨hF,fun i => ?_⟩
      obtain ⟨G,_,hg⟩ := modTest_zero.mp (hh i)
      exact ⟨G,hg⟩)
  rw [physical_dim] at ht
  refine ht.trans (Nat.add_le_add_right ?_ _)
  rw [←hc,←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ => local_bound h (hH i) (hp i) d n

theorem pair_archive (hh : ∀ P : Labels k,LC H * P ∈ atPole D a ↔ P ∈ atPole D a) (hD : 0<D.natDegree)
    (ha : H.totalDegree≤a) (hw : Raw.index H≤w)
    (hp : ∀ P ∈ rack k l a w,π P ∈ rack k l a w)
    (pin msg : ι → k) (μ : ι → ℕ) (d n : ℕ) :
    (l+1)*finrank k (reserve pin msg μ H a w d n)+
        finrank k (poleImage D l (a-H.totalDegree) (w-Raw.index H) a) ≤
      finrank k (poleImage D l a w a)+finrank k (archive pin msg μ H D π l a w d n) := by
  have hs := @curtail_bound k _ (Labels k) _ _ (rack k l a w) (atPole D a)
    (rack k l (a-H.totalDegree) (w-Raw.index H)) (palette l (reserve pin msg μ H a w d n))
  have h₁ := hs (LinearMap.mulLeft k (LC H)) π
  have h₂ := h₁ (pole_finite hD l a w a) (palette_finite (l:=l) (V:=reserve pin msg μ H a w d n))
  have h₃ := h₂ (fun P hP => hp P (palette_mono le_rfl (reserve_le.trans phys_le) hP))
  have h₄ := h₃ (fun P hP => stretch (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩) ha hw hP)
  have h₅ := h₄ hh
  rw [←palette_dim]
  exact h₅

variable [CharP k 2130706433]
theorem pair_surplus (hh : ∀ i,μ i ≤ H.totalDegree+Raw.index H)
    (hcan : ∀ P : Labels k,LC H * P ∈ atPole D a ↔ P ∈ atPole D a) (hD : 0<D.natDegree)
    (ha : w≤a) (hw : w-Raw.index H≤a-H.totalDegree) (hl : a≤l)
    (hp : ∀ P ∈ rack k l a w,π P ∈ rack k l a w)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hn : altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debit l a w H.totalDegree (Raw.index H) n D.natDegree δ c <
      credit l a w H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree) :
    (l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
      (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
      finrank k (archive pin msg (fun i => m-e*μ i) H D π l a w (131071+D.natDegree)
        (n+D.natDegree*a)) := by
  let h := D.natDegree
  let L := altitude (131071+h) H
  let b := H.totalDegree
  let u := Raw.index H
  have h₁ := linear_lower a w (131071+h) (n+h*a)
  have h₂ := residual_columns hn (w-u) h
  have h₃ := full_rank hD ha le_rfl hl
  have h₄ := full_rank hD hw (Nat.sub_le _ _) hl
  have h₅ := pair_reserve hM hh hf hc (131071+h) (n+h*a)
  have h₆ := pair_archive hcan hD hM.size hM.width hp pin msg (fun i => m-e*μ i)
    (131071+h) (n+h*a)
  exact paid (l+1) a n L h δ c _ _ _ _ _ _ (sizeBox a w) (sizeBox (a-b) (w-u))
    (degBox a w) (degBox (a-b) (w-u)) (derBox a w) (derBox (a-b) (w-u))
    (poleBox a w) (poleBox (a-b) (w-u)) h₁ h₂ h₃ h₄ h₅ h₆ hg

theorem pair_witness (hh : ∀ i,μ i ≤ H.totalDegree+Raw.index H)
    (hcan : ∀ P : Labels k,LC H * P ∈ atPole D a ↔ P ∈ atPole D a) (hD : 0<D.natDegree)
    (ha : w≤a) (hw : w-Raw.index H≤a-H.totalDegree) (hl : a≤l)
    (hp : ∀ P ∈ rack k l a w,π P ∈ rack k l a w)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hn : Raw.altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debit l a w H.totalDegree (Raw.index H) n D.natDegree δ 0 <
      credit l a w H.totalDegree (Raw.index H) n (Raw.altitude (131071+D.natDegree) H) D.natDegree) :
    ∃ P ∈ archive pin msg (fun i => m-e*μ i) H D π l a w (131071+D.natDegree)
      (n+D.natDegree*a), ¬LC H ∣ P := by
  let V := archive pin msg (fun i => m-e*μ i) H D π l a w (131071+D.natDegree) (n+D.natDegree*a)
  have h := pair_surplus hh hcan hD ha hw hl hp hf hc hM hn hg
  rw [Nat.mul_zero,zero_add] at h
  by_contra! hp
  have hs := layer_stop (V:=V) (H:=H) (r:=0) archive_le (fun P hP => hp P hP.1)
  rw [layer_start archive_le] at hs
  exact h.not_ge hs

theorem cancel_pair_pole (hH : Raw.Atom R H) (hG : Raw.Atom R G) (hD : D ≠ 0) (P : Labels k) :
    LC (H*G) * P ∈ atPole D a ↔ P ∈ atPole D a := by
  rw [map_mul,mul_assoc,pole_cancel hH hD,pole_cancel hG hD]

theorem archive_factor (hh : H ≠ 0) (hg : G ≠ 0)
    (ha : H.totalDegree+G.totalDegree≤a) (hw : Raw.index H+Raw.index G≤w)
    (hP : P ∈ archive pin msg μ (H*G) D π l a w d n) :
    P ∈ archive pin msg μ H D π l a w d n := by
  obtain ⟨hb,Q,hq,he⟩ := in_archive.mp hP
  refine in_archive.mpr ⟨palette_mono le_rfl ?_ hb,LC G*Q,?_,?_⟩
  · intro F hF
    obtain ⟨h₁,h₂⟩ := in_reserve.mp hF
    refine in_reserve.mpr ⟨h₁,fun i => ?_⟩
    obtain ⟨W,hW⟩ := h₂ i
    exact ⟨G*W,by rw [←mul_assoc];exact hW⟩
  · rw [totalDegree_mul_of_isDomain hh hg,Raw.index_mul hh hg,←Nat.sub_sub,←Nat.sub_sub] at hq
    exact stretch (H:=G) (full_box.mpr ⟨le_rfl,le_rfl⟩) (by omega) (by omega) hq
  · rwa [←mul_assoc,←map_mul]
end Aster71.Banner
end
end AgMerge_BevelRows

section AgMerge_BevelTotals
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}
open Banner
variable {v₀ : Coord → Form k} {T : Labels k} {S : Axis k} {z : k}

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable {Φ : Type} [Field Φ] [Algebra E Φ] {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {U V : Polynomial Φ} {y₀ : Coord → E} {ζ : Φ}

variable {η : ι → ℕ} {t : ℕ}
namespace Hit
variable [CharP k 2130706433] (ctx : Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem stair_cancel (hl : Lift P Z₀ (locator pin J) H γ g (ε*δ) n A Q)
    (hd : D≠0) (hz : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hp : T ∈ archive pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b) (hhp : T ∈ retain H l a w d b r)
    (hm : (∑ i ∈ J,η i)≤t)
    (hb : b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
    (hx : x.degree≤n) (h₁ : g*x.degree+D.natDegree*i≤r) (h₂ : ε*x.degree≤e) :
    (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x=0 := by
  by_contra he
  have ht := trial_height hl.depth hx
    (hl.height_all ctx.degree ctx.reach (by rw [locator_degree,ctx.count])) hhp z i he
  have hg := label_grid hp z i
  have hv := pole_dvd hl.depth hx hc hr (corrected_pole hz _ _ _ _) hp i
  have hu (j) (hj:j∈J) : localX (pin j)^(m-e*(μ j+η j)) ∣
      (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x := by
    obtain ⟨G,hG⟩ := hg j
    exact trial_grid hl.depth hx
      (corrected_moves (ctx.hits j hj) (ctx.zero j hj) (local_factor hj) A Q) hG
  let ϑ := δ+(t-∑ i ∈ J,η i)
  have hx₀ : (∑ i ∈ J,(μ i+η i))+ϑ=altitude d H+t+γ := by
    have hh := ctx.mass
    rw [sum_add_distrib]
    unfold ϑ
    omega
  have hh := Nat.mul_le_mul_left ε (show δ≤ϑ by unfold ϑ;omega)
  have hv' := Nat.mul_le_mul_right x.degree (Nat.add_le_add_left hh g)
  exact root_credit _ _ _ _ _ _ _ _ _ _ hx₀ hb
    (sum_shortfall J (fun i => μ i+η i) e m)
    (trial_roots hd ctx.inj hs he hu hv) (ht.trans_le (Nat.add_le_add_left hv' _)) h₁ h₂

theorem stair_here (hz : Z₀ ≠ 0) (hφ : φ (toE H)=0)
    (hh : Raw.index H≤8) (he : ε=1 ∧ Raw.index H≤5 ∨ ε=2)
    (hd : D≠0) (hz' : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hp : T ∈ archive pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b) (hhp : T ∈ retain H l a w d b r)
    (hm : (∑ i ∈ J,η i)≤t)
    (hb : b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
    (h₁ : g*j+D.natDegree*i≤r) (h₂ : ε*j≤e) :
    Near φ.toRingHom (point E P) (j+1) (toE (atLabel z i T)) := by
  obtain ⟨A,Q,hl⟩ := ctx.lift hh he j
  refine hl.local_order hz ctx.regular (φ:=φ.toRingHom) hφ (deep_iff.mpr fun x hx => ?_)
  have hu := Nat.le_of_lt_succ hx
  exact ctx.stair_cancel hl hd hz' hs hc hr hp hhp hm hb hu
    ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
    ((Nat.mul_le_mul_left ε hu).trans h₂)
theorem stair_triangle (hz : Z₀ ≠ 0) (hφ : φ (toE H)=0)
    (hh : Raw.index H≤8) (he : ε=1 ∧ Raw.index H≤5 ∨ ε=2)
    (hd : D≠0) (hz' : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hp : T ∈ archive pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b) (hhp : T ∈ retain H l a w d b r)
    (hm : (∑ i ∈ J,η i)≤t)
    (hb : b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
    (h₁ : g*j+D.natDegree*i≤r) (h₂ : ε*j≤e) :
    project k φ T ∈ touch φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1) := by
  rw [touch_iff,label_coeff,germ_iff]
  exact ctx.stair_here hz hφ hh he hd hz' hs hc hr hp hhp hm hb h₁ h₂

end Hit
end Aster71.Sprig
end
end AgMerge_BevelTotals

section AgMerge_HingeBalance
set_option autoImplicit false

section PairMotion
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}
open Banner
variable {v₀ : Coord → Form k} {T : Labels k} {S : Axis k} {z : k}

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable {Φ : Type} [Field Φ] [Algebra E Φ] {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {U V : Polynomial Φ} {y₀ : Coord → E} {ζ : Φ}

variable {η : ι → ℕ} {t : ℕ}
namespace Hit
variable [CharP k 2130706433] (ctx : Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem joint_cancel (hl : Lift P Z₀ (locator pin J) H γ g (ε*δ) n A Q)
    (hd : D≠0) (hz : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hp : T ∈ archive pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d (b-r))
    (hm : (∑ i ∈ J,η i)≤t)
    (hb : b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
    (hx : x.degree≤n) (h₁ : g*x.degree+D.natDegree*i≤r) (h₂ : ε*x.degree≤e) :
    (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x=0 := by
  by_contra he
  have hs₁ : T ∈ retain H l a w d b r := by
    refine ⟨1,one_ne_zero,?_⟩
    rw [map_one,map_one,one_mul,Polynomial.natDegree_one,zero_add]
    exact in_ceiling.mpr ⟨T,archive_le hp,by rw [sub_self];exact dvd_zero _⟩
  have ht := trial_height hl.depth hx
    (hl.height_all ctx.degree ctx.reach (by rw [locator_degree,ctx.count])) hs₁ z i he
  have hg := label_grid hp z i
  have hv := pole_dvd hl.depth hx hc hr (corrected_pole hz _ _ _ _) hp i
  have hu (j) (hj:j∈J) : localX (pin j)^(m-e*(μ j+η j)) ∣
      (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x := by
    obtain ⟨G,hG⟩ := hg j
    exact trial_grid hl.depth hx
      (corrected_moves (ctx.hits j hj) (ctx.zero j hj) (local_factor hj) A Q) hG
  let ϑ := δ+(t-∑ i ∈ J,η i)
  have hx₀ : (∑ i ∈ J,(μ i+η i))+ϑ=altitude d H+t+γ := by
    have hh := ctx.mass
    rw [sum_add_distrib]
    unfold ϑ
    omega
  have hh := Nat.mul_le_mul_left ε (show δ≤ϑ by unfold ϑ;omega)
  have hv' := Nat.mul_le_mul_right x.degree (Nat.add_le_add_left hh g)
  exact root_credit _ _ _ _ _ _ _ _ _ _ hx₀ hb
    (sum_shortfall J (fun i => μ i+η i) e m)
    (trial_roots hd ctx.inj hs he hu hv) (ht.trans_le (Nat.add_le_add_left hv' _)) h₁ h₂

theorem joint_here (hz : Z₀ ≠ 0) (hφ : φ (toE H)=0)
    (hh : Raw.index H≤8) (he : ε=1 ∧ Raw.index H≤5 ∨ ε=2)
    (hd : D≠0) (hz' : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hp : T ∈ archive pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d (b-r))
    (hm : (∑ i ∈ J,η i)≤t)
    (hb : b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
    (h₁ : g*j+D.natDegree*i≤r) (h₂ : ε*j≤e) :
    Near φ.toRingHom (point E P) (j+1) (toE (atLabel z i T)) := by
  obtain ⟨A,Q,hl⟩ := ctx.lift hh he j
  refine hl.local_order hz ctx.regular (φ:=φ.toRingHom) hφ (deep_iff.mpr fun x hx => ?_)
  have hu := Nat.le_of_lt_succ hx
  exact ctx.joint_cancel hl hd hz' hs hc hr hp hm hb hu
    ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
    ((Nat.mul_le_mul_left ε hu).trans h₂)
theorem joint_triangle (hz : Z₀ ≠ 0) (hφ : φ (toE H)=0)
    (hh : Raw.index H≤8) (he : ε=1 ∧ Raw.index H≤5 ∨ ε=2)
    (hd : D≠0) (hz' : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hp : T ∈ archive pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d (b-r))
    (hm : (∑ i ∈ J,η i)≤t)
    (hb : b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
    (h₁ : g*j+D.natDegree*i≤r) (h₂ : ε*j≤e) :
    project k φ T ∈ touch φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1) := by
  rw [touch_iff,label_coeff,germ_iff]
  exact ctx.joint_here hz hφ hh he hd hz' hs hc hr hp hm hb h₁ h₂

end Hit
end Aster71.Sprig
end
end PairMotion

section PairStair
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {M : Type} [AddCommGroup M] [Module E M] {z : Labels k → M}
  {V : Submodule k (Labels k)} {bill : ℕ → ℕ}

variable {cap : ℕ → Submodule E M} {μ bdr : ℕ → ℕ}

theorem stair [Module.Finite k V] (hz : faithful H E z) (hv : V≤physically k l a w d n)
    (h₀ : cap 0=⊥) (hc : Monotone cap)
    (hf : ∀ t,Module.Finite E (cap t)) (hm : ∀ t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*μ t)
    (hV : ∀ P ∈ V,z P ∈ cap (w+1))
    (hg : ∑ t ∈ range (w+1),μ t*bdr t ≤ c)
    (hx : ∀ t≤w,∀ y ∈ fleet E z (layer V H l a w d n (bdr t)),y ∈ cap (t+1) → y=0) :
    finrank k V ≤ (l+1)*c+finrank k (layer V H l a w d n (bdr w)) ∧
      ∀ P ∈ layer V H l a w d n (bdr w),LC H ∣ P := by
  have hr : ∀ t≤w,Disjoint (fleet E z (layer V H l a w d n (bdr t))) (cap (t+1)) :=
    fun t ht => Submodule.disjoint_def.mpr (hx t ht)
  have hs : ∀ P ∈ layer V H l a w d n (bdr w),LC H ∣ P :=
    fun P hP => zero_factor hz (hx w le_rfl _ (enters hP) (hV P hP.1))
  have hh : ∑ r ∈ range (bdr w),due w (fun t => (l+1)*μ t) bdr r ≤ (l+1)*c := by
    apply (due_total ..).trans
    simp_rw [Nat.mul_assoc]
    rw [←mul_sum]
    exact Nat.mul_le_mul_left _ hg
  have ht := layer_bill (V:=V) hz (fun r (_ : r < bdr w) => fleet_limit h₀ hc hf hm hV hr r)
  rw [layer_start hv] at ht
  exact ⟨ht.trans (Nat.add_le_add_right hh _),hs⟩

theorem product_stop [Module.Finite k V] {U W : Submodule k (Labels k)}
    (hv : V≤physically k l a w d n) (hu : U≤V) (hw : W≤U)
    (ht : IsRelPrime H G)
    (hx : finrank k V ≤ (l+1)*c+finrank k U ∧ ∀ P ∈ U,LC H ∣ P)
    (hy : finrank k U ≤ (l+1)*e+finrank k W ∧ ∀ P ∈ W,LC G ∣ P) :
    finrank k V ≤ (l+1)*(c+e)+(l+1)*columns (a-(H*G).totalDegree) (w-Raw.index (H*G))
      (w-Raw.index (H*G)) d (n-Raw.altitude d (H*G)) := by
  have hz : ∀ P ∈ layer W (H*G) l a w d n 0,LC (H*G) ∣ P := by
    intro P hP
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    exact fun i => ht.mul_dvd ((Polynomial.C_dvd_iff_dvd_coeff H P).mp (hx.2 P (hw hP.1)) i)
      ((Polynomial.C_dvd_iff_dvd_coeff G P).mp (hy.2 P hP.1) i)
  have he := hw.trans (hu.trans hv)
  have hb := layer_stop he hz
  rw [layer_start he] at hb
  rw [Nat.mul_add,add_assoc]
  exact hx.1.trans (Nat.add_le_add_left (hy.1.trans (Nat.add_le_add_left hb _)) _)
end Aster71.Banner
end
end PairStair
end AgMerge_HingeBalance

section AgMerge_HingeFast
set_option autoImplicit false

section PairTrace
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

variable {G : Form k} {η : I → ℕ} {V : Submodule k (Labels k)}

def visible (H G : MvPolynomial Coord E) (J : K → Coord → E) (Z₀ : Finset K) :=
  (clearSet H J Z₀).filter fun z => eval (J z) G ≠ 0

theorem Trace.stair (τ : Trace ρ fam D S) (hu : Raw.index H ≤ 8)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hη : ∀ i,Precision (grid ρ i) (word ρ fam i) G (η i))
    (hφ : principal φ (toE H))
    (ha : Biv.allowed (131071+D.natDegree)
      (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e)
    (hb : b=limitAt (131071+D.natDegree)
      (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e+D.natDegree*a)
    (hV : V ≤ archive (grid ρ) (word ρ fam) (fun i=>m-e*(μ i+η i)) H D
      (S.swap l) l a w (131071+D.natDegree) b)
    (hy : y ∈ fleet E (project k φ) (layer V H l a w (131071+D.natDegree) b r))
    (hz : z ∈ visible (toE H) (toE G) jets (hits fam jets H))
    (h₁ : 47282*j+D.natDegree*i≤r) (h₂ : hazard (Raw.index H)*j≤e) :
    y ∈ Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1) := by
  obtain ⟨hz₀,hg⟩ := mem_filter.mp hz
  obtain ⟨hz',hr⟩ := mem_filter.mp hz₀
  obtain ⟨hl,hv⟩ := mem_filter.mp hz'
  rw [pderiv_map] at hr
  obtain ⟨J,δ,hc,ctx⟩ := τ.hit hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
  have hε : hazard (Raw.index H)=1 ∧ Raw.index H≤5 ∨ hazard (Raw.index H)=2 := by
    unfold hazard
    split <;> omega
  have hzero : φ (toE H)=0 := (hφ _).mpr dvd_rfl
  have hne := mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
  have hm : (∑ i ∈ J, η i) ≤ altitude (131071+D.natDegree) G := by
    refine (roots_bound (grid_inj ρ) (mt read_zero.mpr hg)
      (μ:=η) (J:=J) ?_).trans (read_degree ctx.degree G)
    exact fun i hi => read_order (ctx.hits i hi) (hη i).divides
  have he : b+e*(altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G+
      (178353-(131071+D.natDegree))) = m*J.card+D.natDegree*a := by
    rw [hb,hc,←Nat.add_sub_assoc ha.1]
    unfold limitAt
    have := ha.fee
    omega
  apply (show fleet E (project k φ) (layer V H l a w (131071+D.natDegree) b r) ≤
    Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1) from ?_) hy
  apply Submodule.span_le.mpr
  rintro _ ⟨T,hT,rfl⟩
  exact ctx.stair_triangle hne hzero hu hε τ.nonzero (dvd_mul_left ..)
    (fun i _ => τ.sites i) τ.clean (τ.residue z hl) (hV hT.1) hT.2 hm he h₁ h₂

end Aster71.Swell
end
end PairTrace

section PairSample
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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


variable {G : MvPolynomial Coord E}

def Allows (b u c v n p : ℕ) :=
  720*(1000000*(p+4))+Tests.fee b u b u+Tests.fee b u c v≤720*n

instance : Decidable (Allows b u₁ c a n p) := by unfold Allows;infer_instance

theorem visible_price (hh : Full family J H b u₁ I₀) (g : Setup family J)
    (hf : G ∈ flat.frame E c a) (hn : ¬ H ∣ G)
    (ha : Allows b u₁ c a n p) (hi : n<I₀.card) :
    1000000*((p:ℚ)+4)<(visible H G J I₀).card := by
  have hs := hh.singular g
  let T := (clearSet H J I₀).filter fun z => eval (J z) G=0
  have ht : (T.card:ℚ) ≤ slice b u₁ c a := by
    rcases T.eq_empty_or_nonempty with h|h
    · rw [h,card_empty,Nat.cast_zero]
      exact slice_pos hh.low hh.small c a
    have sub : T ⊆ I₀ := (filter_subset _ _).trans (filter_subset _ _)
    exact (hh.restrict sub h).intersection g hf hn (fun z hz => (mem_filter.mp hz).2)
  have hc : ((I₀.filter (fun z => eval (J z) (pderiv 3 H)=0)).card:ℚ) +
      (clearSet H J I₀).card = I₀.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
      (fun z => eval (J z) (pderiv 3 H)=0)
  have hd : (T.card:ℚ)+(visible H G J I₀).card=(clearSet H J I₀).card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=clearSet H J I₀)
      (fun z => eval (J z) G=0)
  have hq : 720*(1000000*((p:ℚ)+4))+(Tests.fee b u₁ b u₁:ℚ)+
      Tests.fee b u₁ c a≤720*(n:ℚ) := by unfold Allows at ha; exact_mod_cast ha
  rw [fee_eq,fee_eq] at hq
  unfold Layers.discard at hs
  linarith only [hs,ht,hc,hd,hq,(Nat.cast_lt.mpr hi : (n:ℚ)<I₀.card)]

def admitted (b u : ℕ) := (5≤b ∧ u=5) ∨ (2≤b ∧ u=6)

instance : Decidable (admitted b u₁) := by unfold admitted;infer_instance

theorem admitted.bounds (hp : admitted b u₁) :
    5≤u₁ ∧ 0<vertical u₁ ∧ vertical u₁<horizontal b u₁ ∧
    b-1≤horizontal b u₁ ∧ u₁-3+1≤vertical u₁ ∧
      (u₁≠5 → 2*(b-1)≤horizontal b u₁ ∧ 2*(u₁-3)+1≤vertical u₁) := by
  unfold admitted at hp
  unfold horizontal vertical
  split <;> omega

def plainPrice (b u a w : ℕ) : ℚ :=
  117300^2 * Census.mixed (horizontal b u) (vertical u) b u a w

theorem Tile.plain_eq (hx : Tile B₁ (horizontal b u₁) (vertical u₁)) (a w : ℕ) :
    ticket B₁ 6 b u₁ (117300^2) a w = plainPrice b u₁ a w := by
  unfold ticket Aster71.Layers.charge plainPrice
  rw [hx.x,hx.y]
  unfold Census.mixed
  push_cast
  ring

theorem ordinary_rates (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hp : admitted b u₁) (hx : Tile B₁ (horizontal b u₁) (vertical u₁))
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0) :
    B₁.Scene H I₀ J (fun _ => 1) ((117300:ℚ)^2/6^2) (117300/6) := by
  obtain ⟨_,_,_,hs,_,hg⟩ := hp.bounds
  have hm := h.model hx.toRoom
  by_cases hu : u₁=5
  · subst u₁
    obtain ⟨ha,hb⟩ := simple_surface hm g hx hs h.inside h.vanishes he
    refine ⟨h.prime,hx.toStandard,?_,?_,hb,ha,by positivity,by positivity⟩
    · intro z hz
      rw [thick_one,aeval_eq_eval];exact h.vanishes z hz
    · simpa using card_pos.mpr h.nonempty
  obtain ⟨h₃,h₄⟩ := hg hu
  have hB : Band B₁ H b u₁ (horizontal b u₁) (vertical u₁) 6 :=
    ⟨hm,h.active,h.small,hx.speed,by decide,by decide,h₃,h₄⟩
  have hj := g.jets.sub h.inside (le_refl 3)
  rw [g.base_eq] at hj
  exact hB.unit g.rates (by decide) hj h.vanishes h.nonempty

theorem plain_select (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : 1000000*((p:ℚ)+4)<I₀.card) (hp : admitted b u₁)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*1*(k+1))
    (hslant : ∀z∈I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((p:ℚ)+4) < shared l k μ τ (plainPrice b u₁ a w)
      (plainPrice b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨hu₀,hv₀,hs,_,_,_⟩ := hp.bounds
  obtain ⟨B,hB⟩ := tile hv₀ hs
  have hT := ordinary_rates hh g hp hB he
  obtain ⟨v,hSet⟩ := has_setting (A₀:=((117300:ℚ)^2)) (l₀:=6) hφ hf
    (hh.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  have hv := Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside he))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [hB.plain_eq,hB.plain_eq] at hsum
  exact lt_of_lt_of_le hn hsum

end Aster71.Swell
end
end PairSample
end AgMerge_HingeFast

section AgMerge_HingeBase
set_option autoImplicit false

section PairPrefix
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Finset Banner Biv Contact Census Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a b p q c d e i j k l m n r s t u v w x y : ℕ}

theorem volume_twice (ha : w≤a) (t : ℕ) :
    2 * vol a w t = (w+1-t)*(num t)*(2*a+1+t%2+num t-w) := by
  rw [←volume ha,tail_sum,mul_sum,sum_congr rfl (fun i hi => cross ha (mem_range.mp hi)),
    ←mul_sum,ascending,mul_assoc,show 2*a+1+t%2-w+num t=2*a+1+t%2+num t-w by omega]

theorem row_balance (ha : w≤a) (hj : j+1≤w) (ht : t≤j+1) :
    2*vol a w t+(w-(j+1))*(vol (a-1) j t + vol (a-(w-(j+1))) j t) =
    2*vol (a-(w-(j+1))) (j+1) t+
      (w-(j+1))*(vol a (j+1) t+vol (a-(w-(j+1))+1) (j+1) t) := by
  let d := w-(j+1)
  let x := a-d
  let y := x-j
  let z := j+1-t
  have hx : j+1≤x := by unfold x d;omega
  have hw : w=j+1+d := by unfold d;omega
  have ha' : a=x+d := by unfold x d;omega
  change 2*vol a w t+d*(vol (a-1) j t+vol x j t) =
    2*vol x (j+1) t+d*(vol a (j+1) t+vol (x+1) (j+1) t)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
  rw [mul_add,←mul_assoc, mul_comm 2 2, mul_assoc,volume_twice ha,
    mul_left_comm 2 d,mul_add 2 (vol _ _ _),volume_twice (by omega),volume_twice (by omega),
    mul_add 2,volume_twice (by omega),mul_left_comm 2 d,
    mul_add 2 (vol _ _ _),volume_twice (by omega),volume_twice (by omega)]
  rw [show w+1-t=z+d+1 by unfold z;omega,
    show j+1+1-t=z+1 by unfold z;omega,
    show j+1-t=z by rfl,
    show 2*a+1+t%2+num t-w = x+y+d+t%2+num t by unfold y;omega,
    show 2*(a-1)+1+t%2+num t-j=x+y+2*d-1+t%2+num t by unfold y;omega,
    show 2*x+1+t%2+num t-j=x+y+1+t%2+num t by unfold y;omega,
    show 2*x+1+t%2+num t-(j+1)=x+y+t%2+num t by unfold y;omega,
    show 2*a+1+t%2+num t-(j+1)=x+y+2*d+t%2+num t by unfold y;omega,
    show 2*(x+1)+1+t%2+num t-(j+1)=x+y+2+t%2+num t by unfold y;omega,
    show x+y+2*d-1=x+(y-1)+2*d by unfold y;omega]
  generalize hy : y-1=i
  have he : y=i+1 := by unfold y at *;omega
  rw [he]
  ring

theorem volume_prefix (ha : w≤a) (j : ℕ) :
    (strip a w j).card = ∑ t ∈ range j,vol a w t := by
  induction j with
  | zero => simp [strip]
  | succ j ih =>
    have h := row_split a w 0 j
    rw [slices,ite_eq_left (Nat.zero_le j),Nat.sub_zero,volume ha] at h
    rw [sum_range_succ,←ih]
    exact h

theorem strip_all (ha : w≤a) : (strip a w (w+1)).card=massFast a w := by
  rw [←mass_fast ha,sizeBox]
  refine congrArg Finset.card (filter_true_of_mem ?_)
  intro x hx
  rw [tail_eq]
  rw [entry,ord_eq] at hx
  omega

theorem strip_more (ha : w≤a) (hj : w≤j) :
    (∑ t ∈ range (j+1),vol a w t) = massFast a w := by
  rw [←volume_prefix ha,←strip_all ha]
  congr 1
  ext x
  rw [strip_mem,strip_mem,tail_eq,ord_eq]
  omega

def prefixMass (a w j : ℕ) :=
  let d := w-j
  (2*massFast (a-d) j + d*(massFast a j + massFast (a-d+1) j)
    -d*(massFast (a-1) (j-1) + massFast (a-d) (j-1)))/2

theorem prefix_eq (ha : w≤a) (hj : j≤w) (hp : 0<j) :
    (strip a w (j+1)).card=prefixMass a w j := by
  cases j with
  | zero => omega
  | succ j =>
    have h := sum_congr (s₁:=range (j+1+1)) rfl
      (fun t ht => row_balance ha hj (Nat.le_of_lt_succ (mem_range.mp ht)))
    simp only [sum_add_distrib,←mul_sum] at h
    rw [strip_more (by omega : j≤a-1) (by omega),
        strip_more (by omega : j≤a-(w-(j+1))) (by omega),
        strip_more (by omega : j+1≤a-(w-(j+1))) le_rfl,
        strip_more (by omega : j+1≤a) le_rfl,
        strip_more (by omega : j+1≤a-(w-(j+1))+1) le_rfl] at h
    rw [volume_prefix ha,prefixMass, Nat.succ_sub_one, ←h, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]
end Aster71.Swell
end
end PairPrefix

section PairTiers
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Finset Banner Biv Contact Census Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a b p q c d e i j k l m n r s t u v w x y : ℕ}


variable {z : ℕ}

theorem row_sum (a w q j : ℕ) :
    (∑ t ∈ range j,(Banner.row a w q t).card) = (strip a w (j-q)).card := by
  induction j with
  | zero => simp [strip]
  | succ j ih => rw [sum_range_succ,ih,row_split]

theorem inc_sum (hf : ∀ t,(Banner.row (a-b) (w-u) q t).card ≤ (Banner.row a w 0 t).card) (j : ℕ) :
    (∑ t ∈ range j,increment a w b u q t) =
      (strip a w j).card - (strip (a-b) (w-u) (j-q)).card := by
  have he := sum_congr (s₁:=range j) rfl (fun t _ =>
    show increment a w b u q t+(Banner.row (a-b) (w-u) q t).card=(Banner.row a w 0 t).card from
      Nat.sub_add_cancel (hf t))
  rw [sum_add_distrib,row_sum,row_sum,Nat.sub_zero] at he
  omega

theorem strip_mono (a w : ℕ) (h : i≤ j) :
    (strip a w i).card ≤ (strip a w j).card :=
  card_le_card (fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_lt_of_le
    (mem_filter.mp hx).2 h⟩)

theorem inc_full (hf : ∀ t,(Banner.row (a-b) (w-u) q t).card ≤ (Banner.row a w 0 t).card)
    (ha : w≤a) (hr : w-u≤a-b) (hq : q≤u) (hu : u≤w) :
    (∑ t ∈ range (w+1),increment a w b u q t) ≤ massFast a w-massFast (a-b) (w-u) := by
  rw [inc_sum hf,strip_all ha,←strip_all hr]
  exact Nat.sub_le_sub_left (strip_mono _ _ (by omega)) _

def partialMass (a w b u j : ℕ) :=
  prefixMass a w j - prefixMass (a-b) (w-u) (j-3)

theorem inc_part (hf : ∀ t,(Banner.row (a-b) (w-u) q t).card ≤ (Banner.row a w 0 t).card)
    (ha : w≤a) (hr : w-u≤a-b) (ht : 4≤ j) (hj : j+u≤w) (hq : 3≤q) :
    partialMass a w b u j ≤ (∑ t ∈ range (j+1),increment a w b u q t) := by
  rw [inc_sum hf,partialMass,←prefix_eq ha (by omega) (by omega),←prefix_eq hr (by omega) (by omega)]
  exact Nat.sub_le_sub_left (strip_mono _ _ (by omega)) _

structure Tiers where
  x : ℕ
  y : ℕ
  z : ℕ

def Tiers.cost (h : Tiers) (a w b u i j : ℕ) :=
  (massFast a w - massFast (a-b) (w-u))*h.z -
    (partialMass a w b u i*(h.y-h.x) + partialMass a w b u j*(h.z-h.y))

def Tiers.rowFee (h : Tiers) (i j t : ℕ) :=
  if t≤ i then h.x else if t≤ j then h.y else h.z

theorem piece_sum (f : ℕ → ℕ) (hi : i≤w) (c : ℕ) :
    (∑ t ∈ range (w+1),f t*(if t≤ i then c else 0)) =
      (∑ t ∈ range (i+1),f t)*c := by
  have he : (range (w+1)).filter (fun t => t≤ i)=range (i+1) := by
    ext t; simp only [mem_filter,mem_range];omega
  simp_rw [mul_ite,mul_zero]
  rw [←sum_filter,he,sum_mul]

theorem Tiers.price {h : Tiers}
    (hf : ∀ t,(Banner.row (a-b) (w-u) q t).card ≤ (Banner.row a w 0 t).card)
    (ha : w≤a) (hr : w-u≤a-b) (hi : 4≤ i) (hj : i≤ j) (hw : j+u≤w)
    (hq : 3≤q) (hu : q≤u) (hx : h.x≤h.y) (hy : h.y≤h.z) :
    (∑ t ∈ range (w+1),increment a w b u q t*h.rowFee i j t) ≤ h.cost a w b u i j := by
  let f := increment a w b u q
  have he (t : ℕ) : h.rowFee i j t + ((if t≤ i then h.y-h.x else 0)+
      (if t≤ j then h.z-h.y else 0)) = h.z := by
    unfold rowFee
    split_ifs <;> omega
  have ht := sum_congr (s₁:=range (w+1)) rfl (fun t _ => congrArg (f t * ·) (he t))
  simp only [mul_add,sum_add_distrib] at ht
  rw [piece_sum f (by omega : i≤w),piece_sum f (by omega : j≤w),←sum_mul] at ht
  have h₁ := Nat.mul_le_mul_right h.z (inc_full hf ha hr hu (by omega))
  have h₂ := Nat.mul_le_mul_right (h.y-h.x) (inc_part hf ha hr hi (by omega) hq)
  have h₃ := Nat.mul_le_mul_right (h.z-h.y) (inc_part hf ha hr (hi.trans hj) hw hq)
  unfold cost
  unfold f at ht
  omega
end Aster71.Swell
end
end PairTiers

section PairBill
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

def plainGross (b u a w : ℕ) : ℕ :=
  let s := horizontal b u
  let t := vertical u
  117300 ^ 2 * t * ((6*u*a+6*w*b)*t+12*u*w*s-11*u*w*t)

def plainBill (b u a w : ℕ) : ℕ := (plainGross b u a w + 35999999)/36000000

def plainBillRate (b u : ℕ) := plainBill b u (b-1) (u-2)

theorem plainGross_identity (ht : vertical u₁≤horizontal b u₁) (a w : ℕ) :
    (plainGross b u₁ a w:ℚ) = 36 * plainPrice b u₁ a w := by
  have he : 11*u₁*w*vertical u₁ ≤
      (6*u₁*a+6*w*b)*vertical u₁+12*u₁*w*horizontal b u₁ := by
    refine (Nat.mul_le_mul_left _ ht).trans (le_add_left ?_)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  unfold plainGross plainPrice
  rw [Nat.cast_mul,Nat.cast_sub he]
  unfold Census.mixed
  push_cast
  ring

theorem plainPrice_le (hp : admitted b u₁) (a w : ℕ) :
    plainPrice b u₁ a w ≤ 1000000*(plainBill b u₁ a w:ℚ) := by
  have he := plainGross_identity hp.bounds.2.2.1.le a w
  have hh : (plainGross b u₁ a w:ℚ) ≤ 36000000*(plainBill b u₁ a w:ℚ) := by
    exact_mod_cast (show plainGross b u₁ a w ≤ 36000000*plainBill b u₁ a w by unfold plainBill;omega)
  linarith only [he,hh]


variable {u : ℕ}
def plainBoth (b u a w l : ℕ) := 2*l*plainBill b u a w
def plainDrift (b u l : ℕ) := l*plainBillRate b u

structure plainOffer (b u a w l e p : ℕ) (k y : ℚ) : Prop where
  step : 0≤k
  above : 969*k<y
  cap : y≤969*l
  gain : Cut p (969*(plainBoth b u a w l+plainDrift b u l)) (plainDrift b u l)
    (969*plainBoth b u a w l*47282) y (y-969*k) y (y/969)
  bend : Cut p (969*(plainBoth b u a w l+plainDrift b u l)) (plainDrift b u l)
    (969*plainBoth b u a w l*hazard u) y (y-969*k) e (y/969)
def plainNodeTest (b u a w l e p k y : ℕ) :=
  let m := plainBoth b u a w l
  let n := plainDrift b u l
  decide (969*k<y ∧ y≤969*l) &&
    cutTest p (969*(m+n)) n (969*m*47282) y (y-969*k) y y &&
    cutTest p (969*(m+n)) n (969*m*hazard u) y (y-969*k) e y

theorem plainNode_sound (he : 0<e) (h : plainNodeTest b u a w l e p k j=true) :
    plainOffer b u a w l e p k j := by
  simp only [plainNodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩ := h
  have hp := Nat.sub_pos_of_lt ha
  have hx := cut_sound ((Nat.zero_le _).trans_lt ha) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
  have hy := cut_sound ((Nat.zero_le _).trans_lt ha) hp he ((Nat.zero_le _).trans_lt ha) h₁
  rw [Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩

theorem plainOffer.slope {y : ℚ} (he : 0<e) (h : plainOffer b u a w l e p k y) :
    ∃ κ μ τ : ℚ,47282≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 969=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash p (plainBoth b u a w l) (plainDrift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47282 ((hazard u:ℚ)*y/e)
  have hk : 47282≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,969/κ,y/969,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slash hy he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]
theorem Slash.plainToll (hp : admitted b u) (hl : l<4000000) (hμ : 0<μ) (hk : k<τ)
    (hh : Slash p (plainBoth b u a w l) (plainDrift b u l) k μ τ) :
    Deck.shared l k μ τ (plainPrice b u a w) (plainPrice b u (b-1) (u-2)) ≤
      1000000*((p:ℚ)+4) := by
  let x : ℚ := ⌈τ⌉₊
  let D := μ*τ*(τ-k)
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hx : 0≤x := by unfold x;positivity
  have hD : 0<D := mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*plainPrice b u a w ≤ 1000000*(plainBoth b u a w l:ℚ) := by
    unfold plainBoth
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (plainPrice_le hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*plainPrice b u (b-1) (u-2) ≤ 1000000*x*(plainDrift b u l:ℚ) := by
    unfold plainDrift plainBillRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (plainPrice_le hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤4000000 := by exact_mod_cast hl.le
  have hx' : x ≤ τ+1 := (Nat.ceil_lt_add_one hτ.le).le
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
    (by norm_num : (0:ℚ)≤1000000)) (Nat.cast_nonneg (plainDrift b u l))
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(plainBoth b u a w l:ℚ)+1000000*(τ+1)*(plainDrift b u l:ℚ))/(τ*τ) =
      1000000*(((plainBoth b u a w l:ℚ)+plainDrift b u l)/(τ*τ)+(plainDrift b u l:ℚ)/τ) := by
    field_simp
    <;> ring
  rw [he,mul_div_assoc]
  change ((plainBoth b u a w l:ℚ)+plainDrift b u l)/(τ*τ)+(plainDrift b u l:ℚ)/τ+(plainBoth b u a w l:ℚ)/D<_ at hh
  linarith only [hh]


end Aster71.Swell
end
end PairBill
end AgMerge_HingeBase

set_option autoImplicit false

section PairReject
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

variable {u : ℕ}

def Tiers.test (h : Tiers) (b u a w l e p i j : ℕ) :=
  decide (admitted b u ∧ 0<e ∧ 4≤ i ∧ i≤ j ∧ j+u≤w ∧ w≤a ∧ w-u≤a-b ∧
    b*a<2130706433 ∧ l<4000000 ∧ h.x≤h.y ∧ h.y≤h.z) &&
  plainNodeTest b u a w l e p (u*i/6) h.x &&
  plainNodeTest b u a w l e p (u*j/6) h.y &&
  plainNodeTest b u a w l e p (u*w/6) h.z

theorem Tiers.node {o : Tiers} (hp : o.test b u a w l e p i j=true)
    (hq : q≤u) (hn : n≤w) :
    ∃ k : ℕ, q*n<6*1*(k+1) ∧ plainOffer b u a w l e p k (o.rowFee i j n) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨_,he,_,_,_,_,_,_,_,_,_⟩,hx⟩,hy⟩,hz⟩ := hp
  have step (t : ℕ) (h : n≤t) : q*n<6*1*(u*t/6+1) := by
    have := Nat.mul_le_mul hq h
    omega
  unfold rowFee
  split
  · rename_i h; exact ⟨_,step _ h,plainNode_sound he hx⟩
  split
  · rename_i h; exact ⟨_,step _ h,plainNode_sound he hy⟩
  exact ⟨_,step _ hn,plainNode_sound he hz⟩

theorem Tiers.reject {o : Tiers} (hh : Full family J H b u I₀) (g : Concrete k₀ family J)
    (hp : o.test b u a w l e p i j=true)
    (hn : 1000000*((p:ℚ)+4)<I₀.card)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (hroof : h∈Banner.roof φ l a w (n+1)) (hn' : n≤w)
    (hd : d≤969) (hm : e≤m)
    (ht : ∀z∈I₀,∀ i' j' : ℕ,47282*j'+d*i'≤o.rowFee i j n → hazard u*j'≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i' (j'+1)) :
    h=0 := by
  by_contra h₀
  obtain ⟨k,hu,ho⟩ := node hp ((Banner.width_bound H).trans hh.index.le) hn'
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨had,hpos,_,_,_,_,_,hsmall,hbound,_,_⟩,_⟩,_⟩,_⟩ := hp
  obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope hpos
  refine (hcost.plainToll had hbound hμ hk).not_gt
    (plain_select hh g hn had he hφ hf ρ h₀ hroof hsmall hbound hμ hk hτ hu ?_)
  intro z hz i' j' hij
  have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
  have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
  have h₃ : κ*(μ*τ)<o.rowFee i j n+1 := hb.trans_lt (by linarith)
  have h₄ : hazard u*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr hm)
  obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47282:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
  exact ht z hz i' j' h₅ h₆

end Aster71.Swell
end
end PairReject

section PairBound
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

variable {G : Form k} {η : I → ℕ} {V : Submodule k (Labels k)}

variable {o : Tiers}

theorem Trace.step [Module.Finite k V] (τ : Trace ρ fam D S)
    (h : Rich fam jets R H n) (g : Concrete k fam jets)
    (hn : ¬ toE H ∣ toE G)
    (hm : H.totalDegree≤a) (hw : Raw.index H≤w)
    (hc : Allows H.totalDegree (Raw.index H) G.totalDegree (Raw.index G) n p)
    (ht : o.test H.totalDegree (Raw.index H) a w l e p i j=true)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hη : ∀ i,Precision (grid ρ i) (word ρ fam i) G (η i))
    (ha : Biv.allowed (131071+D.natDegree)
      (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e)
    (hb : b=limitAt (131071+D.natDegree)
      (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e+D.natDegree*a)
    (hV : V ≤ archive (grid ρ) (word ρ fam) (fun i=>m-e*(μ i+η i)) H D
      (S.swap l) l a w (131071+D.natDegree) b) :
    ∃ U : Submodule k (Labels k), U≤V ∧ (finrank k V ≤
      (l+1)*o.cost a w H.totalDegree (Raw.index H) i j+finrank k U ∧
      ∀ P ∈ U,Polynomial.C H ∣ P) := by
  have ht' := ht
  simp only [Tiers.test,Bool.and_eq_true,decide_eq_true_eq] at ht'
  obtain ⟨⟨⟨⟨had,he,hi,hj,hu,hA,hR,_,_,hx,hy⟩,_⟩,_⟩,_⟩ := ht'
  have h8 : Raw.index H≤8 := by unfold admitted at had;omega
  have hf : toE G ∈ flat.frame E G.totalDegree (Raw.index G) := by
    rw [flat_mem,base_degree,base_index]
    exact ⟨le_rfl,le_rfl⟩
  have hv := visible_price h.full g.toSetup hf hn hc h.large
  let I₀ := visible (toE H) (toE G) jets (hits fam jets H)
  have hh : I₀.Nonempty := by
    apply card_pos.mp
    exact_mod_cast (show (0:ℚ)<I₀.card from lt_trans (by positivity) hv)
  have hs : I₀⊆hits fam jets H := (filter_subset _ _).trans (filter_subset _ _)
  have hh' := h.full.restrict hs hh
  have hr : ∀z ∈ I₀,eval (jets z) (pderiv 3 (toE H)) ≠0 :=
    fun z hz => (mem_filter.mp (mem_filter.mp hz).1).2
  obtain ⟨L,hL,hEL,ψ,hψ,hf⟩ := field h.full.prime
  have h₁ : (toE H).totalDegree ≤ a := (base_degree _).le.trans hm
  have h₂ : idx (toE H) ≤ w := (base_index _).le.trans hw
  have h₃ (t : ℕ) := roof_increment hψ h.full.prime.ne_zero h₁ h₂ l t
  have h₄ (t : ℕ) := (view_increment hψ h.full.prime.ne_zero h₁ h₂ t).2
  simp_rw [base_degree,base_index] at h₃ h₄
  have h₅ := Tiers.price h₄ hA hR hi hj hu (Plane.partial_width h.full.derivative)
    ((width_bound _).trans h.full.index.le) hx hy
  have h₆ := hV.trans archive_le
  refine ⟨_,inf_le_left, Banner.stair (project_faithful hψ h.toAtom) h₆
    (roof_start ψ l a w) (roof_mono ψ l a w) (fun _ => roof_finite) (fun t _ => h₃ t)
    (fun P hP => project_cap ψ (physically_le (h₆ hP))) h₅ ?_⟩
  intro t ht' y hy hy'
  refine Tiers.reject hh' g ht hv hr hψ hf ρ hy' ht' τ.short le_rfl ?_
  exact fun z hz i' j' h1 h2 => τ.stair h8 hμ hη hψ ha hb hV hy hz h1 h2
end Aster71.Swell
end
end PairBound

section PairJoint
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

variable {G : Form k} {η : I → ℕ} {V : Submodule k (Labels k)}

variable {o o' : Tiers}

structure Twins (b u n c v p L h : ℕ) : Prop where
  exists_data : ∃ (a w l m e δ i j x y : ℕ) (o o' : Tiers),
    Allows b u c v n x ∧ Allows c v b u p y ∧
    o.test b u a w l e x i j=true ∧ o'.test c v a w l e y i j=true ∧
    Biv.allowed (131071+h) L m e ∧ Funding (b+c) (u+v) L h l a w m e δ
      (o.cost a w b u i j+o'.cost a w c v i j)

theorem Trace.joint (τ : Trace ρ fam D S)
    (h : Rich fam jets R H n) (g : Rich fam jets R G p) (hc : IsRelPrime (toE H) (toE G))
    (q : Concrete k fam jets)
    (hs : Twins H.totalDegree (Raw.index H) n G.totalDegree (Raw.index G) p
      (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) D.natDegree) :
    False := by
  obtain ⟨a,w,l,m,e,δ,i,j,x,y,o,o',hx,hy,ht,hu,ha,hM⟩ := hs.exists_data
  have h0 := h.prime.ne_zero
  have g0 := g.prime.ne_zero
  have hdg := totalDegree_mul_of_isDomain h0 g0
  have hix := index_mul h0 g0
  let d := 131071+D.natDegree
  have he := altitude_mul h0 g0 d
  let L := altitude d H+altitude d G
  let b := limitAt d L m e+D.natDegree*a
  have hb := hM.meter.size
  have hw := hM.meter.width
  have hc' : IsRelPrime H G :=
    h.prime.irreducible.isRelPrime_iff_not_dvd.mpr (fun h' =>
      (h.full.prime.irreducible.isRelPrime_iff_not_dvd.mp hc) (map_dvd _ h'))
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  choose η hη using fun i => precision_exists g.toAtom (grid ρ i) (word ρ fam i)
  let V := archive (grid ρ) (word ρ fam) (fun i => m-e*(μ i+η i)) (H*G) D (S.swap l) l a w d b
  have hV : V ≤ physically k l a w d b := archive_le
  have hH : V ≤ archive (grid ρ) (word ρ fam) (fun i=>m-e*(μ i+η i)) H D
      (S.swap l) l a w d b := fun _ hP => archive_factor h0 g0 hb hw hP
  have hG : V ≤ archive (grid ρ) (word ρ fam) (fun i=>m-e*(η i+μ i)) G D
      (S.swap l) l a w d b := by
    simp_rw [add_comm (η _) (μ _)]
    exact fun _ hP => archive_factor g0 h0 (by omega) (by omega) (by rw [mul_comm G];exact hP)
  obtain ⟨U,hU,hx'⟩ := τ.step h q (h.full.prime.irreducible.isRelPrime_iff_not_dvd.mp hc)
    (by omega : H.totalDegree ≤ a) (by omega : Raw.index H ≤ w) hx ht hμ hη ha rfl hH
  let _ : Module.Finite k U := Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) hU
  obtain ⟨W,hW,hy'⟩ := τ.step g q (g.full.prime.irreducible.isRelPrime_iff_not_dvd.mp hc.symm)
    (by omega : G.totalDegree ≤ a) (by omega : Raw.index G ≤ w) hy hu hη hμ
    (by rw [add_comm (altitude _ G)];exact ha)
    (by rw [add_comm (altitude _ G)]) (hU.trans hG)
  have hz := product_stop hV hU hW hc' hx' hy'
  have hh (i : I) : μ i+η i ≤ (H*G).totalDegree+Raw.index (H*G) := by
    have := contact_bound h.toAtom (hμ i).divides
    have := contact_bound g.toAtom (hη i).divides
    omega
  change Funding _ _ L _ _ _ _ _ _ _ _ at hM
  unfold L at hM
  rw [←hdg,←hix,←he] at hM
  unfold V b L at hz
  rw [←he] at hz
  exact hz.not_gt (pair_surplus hh (cancel_pair_pole h.toAtom g.toAtom τ.nonzero)
    τ.positive hM.large hM.small hM.labels S.stable (fun i => (hμ i).times (hη i))
    IRSProfile.card_index hM.meter hM.whole hM.extra)

end Aster71.Swell
end
end PairJoint

section PairPlan
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Finset Banner Biv Contact Census Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a b p q c d e i j k l m n r s t u v w x y : ℕ}


open Tests
variable {h L δ : ℕ}

theorem coupon {z : Block} (ht : a≤l) (hx : z.passes b u a w l 0 c i=true)
    (hh : h≤969) (hl : i≤L) (hr : L≤z.top)
    (hd : (131071+h)*b≤L) :
    allowed (131071+h) L z.depth z.scale ∧
    Funding b u L h l a w z.depth z.scale z.charge c := by
  rcases z with ⟨m,e,j,δ⟩
  simp only [Block.passes,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨_,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  change L≤j at hr
  have ha : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178353-(131071+h)≤j+178353-131071 by omega)
    unfold limitAt
    omega
  have hV := hm
  simp only [meterTest,Bool.and_eq_true,decide_eq_true_eq] at hV
  obtain ⟨⟨⟨_,_,hA,hR⟩,_⟩,_⟩ := hV
  exact ⟨allowed_down ha hr hh,meter_sound hm,hA,hR,ht,hw,
    Good.trapezoid ha hi hj (corner_sound hA hR h₀) (corner_sound hA hR h₁)
      (corner_sound hA hR h₂) (corner_sound hA hR h₃) hh hl hr hd⟩

theorem cheaper (hf : Funding b u L h l a w m e δ p) (hx : n≤p) :
    Funding b u L h l a w m e δ n := by
  refine { hf with extra := lt_of_le_of_lt ?_ hf.extra }
  unfold debit
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left hx _)) _

structure Coupon where
  a : ℕ
  w : ℕ
  l : ℕ
  c : ℕ
  block : Block
  fst : Tiers
  snd : Tiers

def ready (b u : ℕ) : ℕ → List Coupon → Bool
  | i,[] => decide ((b+u)*178353 ≤ i)
  | i,z::zs => decide (z.a≤z.l) && z.block.passes b u z.a z.w z.l 0 z.c i &&
      ready b u z.block.top zs

def fitsOne (b u c v x y : ℕ) (z : Coupon) :=
  let i := z.w/3
  let j := 2*z.w/3
  z.fst.test b u z.a z.w z.l z.block.scale x i j &&
    z.snd.test c v z.a z.w z.l z.block.scale y i j &&
    decide (z.fst.cost z.a z.w b u i j + z.snd.cost z.a z.w c v i j ≤ z.c)

theorem available {zs : List Coupon} (hr : ready (b+c) (u+v) i zs=true)
    (hf : zs.all (fitsOne b u c v x y)=true) (hx : Allows b u c v n x) (hy : Allows c v b u p y)
    (hh : h≤969) (hl : i≤L) (ht : L<(b+c+(u+v))*178353) (hd : (131071+h)*(b+c)≤L) :
    Twins b u n c v p L h := by
  induction zs generalizing i with
  | nil => rw [ready,decide_eq_true_eq] at hr;omega
  | cons z zs ih =>
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at hr
    rw [List.all_cons,Bool.and_eq_true] at hf
    by_cases he : L≤z.block.top
    · have ⟨ha,hb⟩ := coupon hr.1.1 hr.1.2 hh hl he hd
      obtain ⟨hz,_⟩ := hf
      simp only [fitsOne,Bool.and_eq_true,decide_eq_true_eq] at hz
      exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,hx,hy,hz.1.1,hz.1.2,ha,cheaper hb hz.2⟩
    exact ih hr.2 hf.2 (by omega)

def JointPlan (b u n c v p : ℕ) :=
  Below b u (229+b) (98+u) n ∧ Below c v (229+c) (98+v) p ∧
    ∀ L h : ℕ,h≤969 → (131071+h)*(b+c)≤L → L<(b+c+(u+v))*178353 →
      Twins b u n c v p L h

theorem planned {zs : List Coupon} (hr : ready (b+c) (u+v) (131071*(b+c)) zs=true)
    (hf : zs.all (fitsOne b u c v x y)=true)
    (hc : Allows b u c v n x ∧ Allows c v b u p y ∧
      Below b u (229+b) (98+u) n ∧ Below c v (229+c) (98+v) p) :
    JointPlan b u n c v p := by
  refine ⟨hc.2.2.1,hc.2.2.2,fun L h hh hd ht => available hr hf hc.1 hc.2.1 hh ?_ ht hd⟩
  exact (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd

end Aster71.Swell
end
end PairPlan
