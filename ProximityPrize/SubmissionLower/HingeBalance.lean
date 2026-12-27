-- PairMotion
import ProximityPrize.SubmissionLower.BevelRows
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false

section PairMotion
set_option autoImplicit false
set_option Elab.async false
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
set_option Elab.async false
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
