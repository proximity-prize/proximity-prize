import ProximityPrize.SubmissionLower.RevisedPartition
set_option linter.all false

set_option Elab.async false
-- Source module RevisedPowers
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
/- AtlasSimplex71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
theorem full_simplex (a : ℕ) (ha : a ≤ 14448) : standard (Fin 5) Ω ^ a ≤ stageBox := by
  rw [standard_pow]
  intro f hf
  rw [MvPolynomial.mem_restrictTotalDegree,MvPolynomial.totalDegree] at hf
  rw [stageBox,paddedBox,boxSpace,MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have hh := (Finset.sup_le_iff.mp hf) m hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_five] at hh
  change m 0 + m 1 + m 2 ≤ 88024 ∧ m 1 + 2*m 2 ≤ 28896 ∧ _
  refine ⟨by omega, by omega,?_⟩
  intro i
  fin_cases i
  · change m 3 ≤ 3119999+1;omega
  change m 4 ≤ 276799+1;omega
theorem degree_power_sub {a : ℕ} (P : Ideal R) (h : standard (Fin 5) Ω ^ a ≤ stageBox) :
    (a:ℚ)^dim P*deg P (standard (Fin 5) Ω) ≤ deg P stageBox := by
  rw [←deg_pow (standard_good _ _)]
  exact deg_mono P ((standard_good _ _).pow a) (padded_good slots Ω Atlas71.Physical.Revised.limits) h
theorem area5_standard (hp : P.IsPrime) (hd : dim P = d) :
    (14448/88024:ℚ)^d*deg P (standard (Fin 5) Ω) ≤ area5 P d := by
  have h := degree_power_sub P (full_simplex 14448 le_rfl)
  rw [hd] at h
  rw [div_pow,div_mul_eq_mul_div,area5]
  exact div_le_div_of_nonneg_right h (by positivity)
theorem area5_floor (hp : P.IsPrime) (hd : dim P = d) :
    (14448/88024:ℚ)^d ≤ area5 P d := by
  let D := standard (Fin 5) Ω
  have hh : 0 < deg P D := deg_positive hp.ne_top (standard_good ..) (standard_ample _ _)
  have h : 1 ≤ deg P D := by
    unfold deg mixed at hh ⊢
    have hcast : (0:ℤ) < symbol P (List.replicate (dim P) D) := by exact_mod_cast hh
    exact_mod_cast (show (1:ℤ) ≤ symbol P (List.replicate (dim P) D) by omega)
  exact le_trans (le_mul_of_one_le_right (by positivity) h) (area5_standard hp hd)
theorem parts_count (hp : ∀ P ∈ I₀, P.IsPrime) (hd : ∀ P ∈ I₀, dim P = d)
    (hs : (∑ P ∈ I₀, area5 P d) ≤ x) : (I₀.card:ℚ)*(14448/88024:ℚ)^d ≤ x := by
  simpa using (sum_le_sum (s:=I₀) fun i hi => area5_floor (hp i hi) (hd i hi)).trans hs
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasPowerBase71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ κ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [Fintype κ] [Fintype σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable {A : Submodule K (MvPolynomial ι K)} {U : κ → Submodule K (MvPolynomial ι K)}
variable {l : List (Submodule K (MvPolynomial ι K))}
variable {θ : MvPolynomial ι K →ₐ[K] E} {δ : MvPolynomial σ K →ₐ[K] L}
variable {π : MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable {I : Ideal (MvPolynomial ι K)} {J : Ideal (MvPolynomial σ K)}
open scoped nonZeroDivisors
variable {n p : ℕ} {j : σ}
def PowersFree (π : R →ₐ[K] S) (J : Ideal S) (n : ℕ) (j : σ) : Prop :=
  ∀ r : Fin n → R, (∑ i, π (r i) * MvPolynomial.X j ^ i.val) ∈ J → ∀ i, π (r i) ∈ J
theorem PowersFree.indep (hp : PowersFree π (RingHom.ker δ) n j)
    (hm : Ratios θ) (h : δ.comp π = castTo θ L) :
    LinearIndependent E (fun i : Fin n => δ (MvPolynomial.X j) ^ i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  choose a b hb ha using fun i => hm (c i)
  let D := ∏ i, b i
  let f := fun i => a i * ∏ j ∈ univ.erase i, b j
  have hn : θ D ≠ 0 := by
    unfold D;rw [map_prod];exact prod_ne_zero_iff.mpr fun i _ => hb i
  have hh (i) : θ (f i) = θ D * c i := by
    have hx : b i * (∏ j ∈ univ.erase i, b j) = D := mul_prod_erase _ b (mem_univ _)
    rw [←ha i,←hx,map_mul]
    rw [map_mul]
    field_simp [hb i]
  have hv (i) : δ (π (f i)) = algebraMap E L (θ D * c i) := by
    rw [← hh,←AlgHom.comp_apply,h]
    rfl
  have ht : (∑ i, π (f i) * MvPolynomial.X j ^ i.val) ∈ RingHom.ker δ := by
    rw [RingHom.mem_ker,map_sum]
    simp only [Algebra.smul_def] at hc
    simp only [map_mul,hv,map_pow,mul_assoc]
    rw [←mul_sum]
    exact mul_eq_zero_of_right _ hc
  have hz := RingHom.mem_ker.mp (hp f ht i)
  change δ (π (f i)) = 0 at hz
  rw [hv] at hz
  exact (mul_eq_zero.mp ((map_eq_zero_iff _ (algebraMap E L).injective).mp hz)).resolve_left hn
theorem PowersFree.size (hp : PowersFree π (RingHom.ker δ) n j)
    (hm : Ratios θ) (h : δ.comp π = castTo θ L) {m : ℕ} (he : n ≤ m) :
    n ≤ extensionSize E δ m := by
  have := ((standard_good σ K).pow m).2
  let U := «over» E ((standard σ K ^ m : Submodule K S).map δ.toLinearMap)
  have hu (i : Fin n) : δ (MvPolynomial.X j) ^ i.val ∈ U := by
    apply over_mem
    refine ⟨MvPolynomial.X j ^ i.val,?_,map_pow δ _ _⟩
    change MvPolynomial.X j ^ i.val ∈ standard σ K ^ m
    rw [standard_pow,mem_restrictTotalDegree]
    exact ((totalDegree_pow _ _).trans (by simpa using (i.isLt.le.trans he)))
  haveI : Module.Finite E U := by unfold U;infer_instance
  simpa [extensionSize,U] using ((hp.indep hm h).codRestrict U hu).fintype_card_le_finrank
end Atlas71.Multi
end
end

/- AtlasPowerFloor71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ κ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [Fintype κ] [Fintype σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable {A : Submodule K (MvPolynomial ι K)} {U : κ → Submodule K (MvPolynomial ι K)}
variable {l : List (Submodule K (MvPolynomial ι K))}
variable {θ : MvPolynomial ι K →ₐ[K] E} {δ : MvPolynomial σ K →ₐ[K] L}
variable {π : MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable {I : Ideal (MvPolynomial ι K)} {J : Ideal (MvPolynomial σ K)}
open scoped nonZeroDivisors
variable {n p : ℕ} {j : σ}
variable [Infinite K]
theorem powers_projection (hm : Ratios θ) (h : δ.comp π = castTo θ L)
    (hd : dim (RingHom.ker δ) = dim (RingHom.ker θ)) (hfree : PowersFree π (RingHom.ker δ) n j) :
    ∃ d : ℕ, n ≤ d ∧ ∀ l : List (Submodule K R), ProperList l →
      dim (RingHom.ker θ) ≤ l.length →
      mixed (RingHom.ker δ) (l.map (carry π)) = (d:ℚ)*mixed (RingHom.ker θ) l := by
  let I := RingHom.ker θ
  let p := List.replicate (dim I) (standard ι K)
  have hp : ProperList p := ProperList.replicate (standard_good _ _) _
  have hq : dim (RingHom.ker θ) ≤ p.length := (List.length_replicate ..).ge
  have hpos : 0 < mixed I p := deg_positive (RingHom.ker_isPrime θ).ne_top
    (standard_good _ _) (standard_ample _ _)
  obtain ⟨r,hr⟩ := horizontal hm h hp (hd.le.trans hq) hq
  refine ⟨extensionSize E δ (r+n),hfree.size hm h (Nat.le_add_left ..),?_⟩
  intro l hl hd'
  obtain ⟨s,hs⟩ := horizontal hm h hl (hd.le.trans hd') hd'
  have he := (hr (r+n+s) (by omega)).symm.trans (hr (r+n) (Nat.le_add_right ..))
  rw [hs (r+n+s) (by omega),mul_right_cancel₀ hpos.ne' he]
theorem projection_floor (hj : J.IsPrime)
    (π : R →ₐ[K] S) (hd : dim J = dim (J.comap π)) (hfree : PowersFree π J n j) :
    ∃ d : ℕ, n ≤ d ∧ ∀ l : List (Submodule K R), ProperList l →
      dim (J.comap π) ≤ l.length →
      mixed J (l.map (carry π)) = (d:ℚ)*mixed (J.comap π) l := by
  let I := J.comap π
  let : I.IsPrime := hj.comap π
  let L := FractionRing (S ⧸ J)
  let E := FractionRing (R ⧸ I)
  let ψ := (geomPoint J).comp π
  have he : RingHom.ker ψ = I := congrArg (fun Q : Ideal S => Q.comap π) (ker_geomPoint J)
  let g := Ideal.Quotient.liftₐ I ψ (fun x hx => show x ∈ RingHom.ker ψ by rw [he];exact hx)
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [← he];exact hx)
  let u : E →ₐ[K] L := IsFractionRing.liftAlgHom hg
  let : Algebra E L := u.toRingHom.toAlgebra
  let : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun x => (u.commutes x).symm
  have h : (geomPoint J).comp π = castTo (geomPoint I) L := by
    apply AlgHom.ext
    intro x
    change ψ x = u (algebraMap (R ⧸ I) E (Ideal.Quotient.mk I x))
    rw [show u = IsFractionRing.liftAlgHom hg from rfl,IsFractionRing.liftAlgHom_apply,
      IsFractionRing.lift_algebraMap]
    rfl
  have hh := powers_projection (j:=j) (n:=n) (geom_ratios I) h (by rw [ker_geomPoint,ker_geomPoint];exact hd)
    (by rw [ker_geomPoint];exact hfree)
  rw [ker_geomPoint,ker_geomPoint] at hh
  exact hh
end Atlas71.Multi
end
end

/- AtlasPowerTangent71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ κ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [Fintype κ] [Fintype σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable {A : Submodule K (MvPolynomial ι K)} {U : κ → Submodule K (MvPolynomial ι K)}
variable {l : List (Submodule K (MvPolynomial ι K))}
variable {θ : MvPolynomial ι K →ₐ[K] E} {δ : MvPolynomial σ K →ₐ[K] L}
variable {π : MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable {I : Ideal (MvPolynomial ι K)} {J : Ideal (MvPolynomial σ K)}
open scoped nonZeroDivisors
variable {n p : ℕ} {j : σ}
theorem derivation_free [CharP K p] (hp : J.IsPrime) (D : Derivation K S S)
    (hj : D (MvPolynomial.X j) ∉ J) (hπ : ∀ r, D (π r) = 0)
    (hD : ∀ f ∈ J, D f ∈ J) (h : n ≤ p) : PowersFree π J n j := by
  induction n with
  | zero => exact fun _ _ i => Fin.elim0 i
  | succ n ih =>
    intro r hr i
    let x := (MvPolynomial.X j : S)
    let g : Fin n → R := fun i => (i.succ.val:R) * r i.succ
    have he : D (∑ i, π (r i) * x ^ i.val) = D x * (∑ i, π (g i) * x ^ i.val) := by
      rw [Fin.sum_univ_succ,map_add,Fin.val_zero,pow_zero,mul_one,hπ,zero_add,map_sum,mul_sum]
      apply sum_congr rfl
      intro b _
      rw [Derivation.leibniz,hπ,Derivation.leibniz_pow,smul_zero,add_zero,smul_eq_mul,
        nsmul_eq_mul,Fin.val_succ,Nat.add_sub_cancel]
      unfold g
      rw [map_mul,map_natCast,Fin.val_succ]
      ring
    have hm := hD _ hr
    rw [he] at hm
    have ht := ih (by omega) g ((hp.mem_or_mem hm).resolve_left hj)
    have hs (v : Fin n) : π (r v.succ) ∈ J := by
      have hn : (v.succ.val:K) ≠ 0 := by
        rw [Ne,CharP.cast_eq_zero_iff K p]
        exact Nat.not_dvd_of_pos_of_lt (by simp) (v.succ.isLt.trans_le h)
      have hh := ht v
      unfold g at hh
      rw [map_mul,map_natCast] at hh
      refine (hp.mem_or_mem hh).resolve_left ?_
      rw [←map_natCast (algebraMap K S)]
      exact fun hz => hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hz
        ((isUnit_iff_ne_zero.mpr hn).map _))
    refine Fin.cases ?_ hs i
    rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero,mul_one] at hr
    exact (J.add_mem_iff_left (J.sum_mem fun v _ => Ideal.mul_mem_right _ _ (hs v))).mp hr
theorem kills_rename {f : ι → σ} (D : Derivation K S S)
    (hx : ∀ i, D (MvPolynomial.X (f i)) = 0) (a : R) :
    D (rename f a) = 0 := by
  induction a using MvPolynomial.induction_on with
  | C c => rw [rename_C];exact D.map_algebraMap _
  | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | mul_X a i ha => rw [map_mul,rename_X,Derivation.leibniz,hx,ha,smul_zero,smul_zero,add_zero]
end Atlas71.Multi
end
end

/- AtlasPowerJet71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
theorem one_free (h : ¬ OneLight P) (hf : F ∈ P) : pderiv 3 F ∈ P ∧ pderiv 4 F ∈ P :=
  ⟨Classical.byContradiction fun h' => h ⟨F,hf,Or.inl h'⟩,Classical.byContradiction fun h' => h ⟨F,hf,Or.inr h'⟩⟩
theorem seed_normal (hp : P.IsPrime) (h : ¬TwoLight P) :
    ∃ D : Derivation Ω R R, (∀ f ∈ P, D f ∈ P) ∧
      (∀ i, D (MvPolynomial.X (xSlot slots i)) = 0) ∧ ∃ j, D (MvPolynomial.X j) ∉ P := by
  by_cases hh : OneLight P
  · obtain ⟨F,hF,h'⟩ := hh
    let D : Derivation Ω R R := (pderiv 3 F) • pderiv 4 - (pderiv 4 F) • pderiv 3
    have he (i : Fin 5) : D (MvPolynomial.X i) = pderiv 3 F * pderiv 4 (MvPolynomial.X i : R) -
        pderiv 4 F * pderiv 3 (MvPolynomial.X i : R) := rfl
    refine ⟨D,fun f hf => Classical.byContradiction fun hn => h ⟨F,hF,f,hf,hn⟩,?_,?_⟩
    · intro i
      rw [he,pderiv_X_of_ne (show xSlot slots i ≠ 4 by fin_cases i <;> decide),
        pderiv_X_of_ne (show xSlot slots i ≠ 3 by fin_cases i <;> decide),mul_zero,mul_zero,sub_zero]
    rcases h' with h'|h'
    · exact ⟨4,by rw [he,pderiv_X_self,pderiv_X_of_ne (show (4:Fin 5) ≠ 3 by decide)]
                  simpa using h'⟩
    exact ⟨3,by rw [he,pderiv_X_self,pderiv_X_of_ne (show (3:Fin 5) ≠ 4 by decide)]
                simpa using h'⟩
  refine ⟨pderiv 3,fun f hf => (one_free hh hf).1,fun i =>
    pderiv_X_of_ne (show xSlot slots i ≠ 3 by fin_cases i <;> decide),3,?_⟩
  rw [pderiv_X_self]
  exact hp.one_notMem
theorem powers_jet (hp : P.IsPrime) (h : ¬ TwoLight P) :
    ∃ j, PowersFree fromJet P p7000 j := by
  let : CharP Ω p7000 := charP_of_injective_ringHom (algebraMap BaseField Ω).injective p7000
  obtain ⟨D,hd,hv,j,hj⟩ := seed_normal hp h
  exact ⟨j,derivation_free hp D hj (kills_rename D hv) hd le_rfl⟩
theorem jet_bound (hp : P.IsPrime) (h : ¬ TwoLight P) (hd : dim P = dim (jetIdeal P)) :
    (p7000:ℚ)*deg (jetIdeal P) jetBox ≤ deg P «Y» := by
  obtain ⟨j,hj⟩ := powers_jet hp h
  obtain ⟨a,ha,he⟩ := projection_floor hp fromJet hd hj
  have hh := he _ (ProperList.replicate jet_box_good (dim P)) (by
    rw [List.length_replicate];exact hd.ge)
  rw [List.map_replicate,show carry fromJet jetBox = «Y» from jet_box_eq] at hh
  rw [deg,deg,hh,hd]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (deg_nonneg jet_box_good _)
end Iris71.Certificate.Corridor.Section
end
end
/- AtlasPowerAxis71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
def jetMass (P : Ideal R) := deg (jetIdeal P) jetBox/88024^(dim (jetIdeal P))
theorem jetMass_nn (P : Ideal R) : 0 ≤ jetMass P :=
  div_nonneg (deg_nonneg jet_box_good _) (by positivity)
theorem jetMass_top (hp : P.IsPrime) (hd : dim (jetIdeal P) = 3) :
    jetMass P = Dual.V := by
  have hz : jetIdeal P = ⊥ := (prime_eq_of_dim (show (⊥ : Ideal JetRing).IsPrime from inferInstance)
    (hp.comap fromJet).ne_top bot_le (by rw [dim_zero_ideal,Fintype.card_fin];exact hd.ge)).symm
  let V := boxSpace threeSlots Ω 88021 28892 (rest orderBoth limits)
  have hn : V ≠ ⊥ := by
    have he : (1:JetRing) ∈ V := box_one threeSlots
    intro h
    rw [h,Submodule.mem_bot] at he
    exact one_ne_zero he
  obtain ⟨d,q⟩ := data_exists (E:=threeSlots) (A:=rest orderBoth limits) MonomialOrder.lex
    (Fintype.card_fin 3) le_rfl hn le_rfl
  have he : d 0 = spaceMass 3 (rest orderBoth limits) := q.volume
  rw [jetMass,hd,hz,jetBox,q.stage.dim_deg.2,he,base_mass]
  ring
theorem jet_wide : «Y» ≤ stageBox := by
  intro f hf
  obtain ⟨h₁,h₂,h₃⟩ := (box_mem slots).mp hf
  apply (box_mem slots).mpr
  exact ⟨h₁,h₂,fun i => (h₃ i).trans (by fin_cases i <;> exact Nat.zero_le _)⟩
theorem jet_cost (hp : P.IsPrime) (h : ¬TwoLight P) (hd : dim P = dim (jetIdeal P)) :
    (p7000:ℚ)*jetMass P ≤ area5 P (dim P) := by
  have hh := (jet_bound hp h hd).trans (deg_mono _ jet_good (padded_good ..) jet_wide)
  rw [area5,jetMass,←hd,←mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (by positivity)
end Iris71.Certificate.Corridor.Section
end
end
end

-- Source module RevisedBases
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
/- AtlasCylinder71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Last
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {n i : ℕ}
local notation "B" => MvPolynomial (Fin n) k
local notation "A" => MvPolynomial (Fin (n+1)) k
variable {P : Ideal (MvPolynomial (Fin (n+1)) k)} {F : MvPolynomial (Fin (n+1)) k}
open Atlas71.Multi Koala73.Geometry Algebra
variable {I : Ideal (MvPolynomial (Fin n) k)}
variable {U : Submodule k (MvPolynomial (Fin n) k)}
abbrev incl (k : Type) [Field k] (n : ℕ) :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin (n+1)) k := rename Fin.castSucc
def axes (I : Ideal B) : A →ₐ[k] Polynomial (B ⧸ I) :=
  (Polynomial.mapAlgHom (Ideal.Quotient.mkₐ k I)).comp (roll k n).toAlgHom
def cyl (I : Ideal B) := RingHom.ker (axes I)
def base (P : Ideal A) := P.comap (incl k n)
theorem axes_eq (f : A) : axes I f = Polynomial.map (Ideal.Quotient.mk I) (roll k n f) := rfl
theorem cylinder_prime (hp : I.IsPrime) : (cyl I).IsPrime := RingHom.ker_isPrime _
theorem cylinder_mem (f : A) : f ∈ cyl I ↔ ∀ i, (roll k n f).coeff i ∈ I := by
  rw [cyl,RingHom.mem_ker,axes_eq,Polynomial.ext_iff]
  simp only [Polynomial.coeff_zero,Polynomial.coeff_map,Ideal.Quotient.eq_zero_iff_mem]
theorem cylinder_dim (hp : I.IsPrime) : dim (cyl I) = dim I + 1 := by
  have hs : Function.Surjective (axes I) := (Polynomial.map_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective).comp (roll k n).surjective
  have he := AlgEquiv.trdeg_eq (R:=k) («A»:=A ⧸ cyl I) (A':=Polynomial (B ⧸ I))
    (Ideal.quotientKerAlgEquivOfSurjective (f:=axes I) hs)
  rw [←trdeg_add_eq k (B ⧸ I) («A»:=Polynomial (B ⧸ I)),Polynomial.trdeg_of_isDomain,quotient_dimension hp,
    quotient_dimension (cylinder_prime hp)] at he
  exact_mod_cast he
theorem roll_X : roll k n (MvPolynomial.X (Fin.last n)) = Polynomial.X := by
  rw [roll_eq,rename_X,finRotate_last,finSuccEquiv_X_zero]
theorem cyl_le (P : Ideal A) : cyl (base P) ≤ P := by
  intro f hf
  have hh := (cylinder_mem f).mp hf
  have he : f = ∑ i ∈ (roll k n f).support,
      incl k n ((roll k n f).coeff i) * MvPolynomial.X (Fin.last n)^i := by
    apply (roll k n).injective
    rw [map_sum]
    simp only [map_mul, map_pow, roll_X, incl, roll_rename]
    exact Polynomial.as_sum_support_C_mul_X_pow _
  rw [he]
  exact P.sum_mem (fun i _ => Ideal.mul_mem_right _ _ (hh i))
theorem base_step (hp : P.IsPrime) : dim P ≤ dim (base P) + 1 :=
  (dim_anti (cyl_le P)).trans_eq (cylinder_dim (hp.comap (incl k n)))
theorem cylinder_of_dim (hp : P.IsPrime) (hd : dim (base P) < dim P) : cyl (base P) = P :=
  prime_eq_of_dim (cylinder_prime (hp.comap _)) hp.ne_top (cyl_le P)
    (by rw [cylinder_dim (I:=base P) (hp.comap (incl k n))];exact hd)
end Atlas71.Last
end
end

/- AtlasCylinderCut71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Last
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {n i : ℕ}
local notation "B" => MvPolynomial (Fin n) k
local notation "A" => MvPolynomial (Fin (n+1)) k
variable {P : Ideal (MvPolynomial (Fin (n+1)) k)} {F : MvPolynomial (Fin (n+1)) k}
open Atlas71.Multi Koala73.Geometry Algebra
variable {I : Ideal (MvPolynomial (Fin n) k)}
variable {U : Submodule k (MvPolynomial (Fin n) k)}
local notation "tₓ" => (MvPolynomial.X (Fin.last n) : A)
theorem axes_surj (I : Ideal B) : Function.Surjective (axes I) :=
  (Polynomial.map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).comp
    (roll k n).surjective
theorem axes_t (I : Ideal B) : axes I tₓ = Polynomial.X := by
  rw [axes_eq,roll_X,Polynomial.map_X]
theorem axes_incl (I : Ideal B) (f : B) :
    axes I (incl k n f) = Polynomial.C (Ideal.Quotient.mk I f) := by
  rw [axes_eq,incl,roll_rename,Polynomial.map_C]
theorem cyl_comap (I : Ideal B) : base (cyl I) = I := by
  ext f
  rw [base,Ideal.mem_comap,cyl,RingHom.mem_ker,axes_incl,Polynomial.C_eq_zero,
    Ideal.Quotient.eq_zero_iff_mem]
def atZero (I : Ideal B) : A →ₐ[k] B ⧸ I :=
  ((Polynomial.aeval 0).restrictScalars k).comp (axes I)
theorem atZero_eq (I : Ideal B) (f : A) :
    atZero I f = Polynomial.eval 0 (axes I f) := rfl
theorem atZero_comap (I : Ideal B) : base (RingHom.ker (atZero I)) = I := by
  ext f
  rw [base,Ideal.mem_comap,RingHom.mem_ker,atZero_eq,axes_incl,
    Polynomial.eval_C,Ideal.Quotient.eq_zero_iff_mem]
theorem atZero_cut (I : Ideal B) : cyl I ⊔ Ideal.span {tₓ} = RingHom.ker (atZero I) := by
  apply le_antisymm
  · apply sup_le
    · intro f hf
      have hh : axes I f = 0 := hf
      rw [RingHom.mem_ker,atZero_eq,hh,Polynomial.eval_zero]
    rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,atZero_eq,axes_t,Polynomial.eval_X]
  intro f hf
  rw [RingHom.mem_ker,atZero_eq,←Polynomial.coeff_zero_eq_eval_zero] at hf
  obtain ⟨g,hg⟩ := Polynomial.X_dvd_iff.mpr hf
  obtain ⟨u,rfl⟩ := axes_surj I g
  have he : f - tₓ * u ∈ cyl I := by
    rw [cyl,RingHom.mem_ker,map_sub,map_mul,axes_t,hg,sub_self]
  exact Submodule.mem_sup.mpr ⟨_,he,_,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),sub_add_cancel _ _⟩
theorem atZero_dim (hp : I.IsPrime) : dim (RingHom.ker (atZero I)) = dim I := by
  have hs : Function.Surjective (atZero I) := by
    intro z
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨incl k n y,by rw [atZero_eq,axes_incl,Polynomial.eval_C]⟩
  have he := AlgEquiv.trdeg_eq (R:=k) («A»:=A ⧸ RingHom.ker (atZero I)) (A':=B ⧸ I)
    (Ideal.quotientKerAlgEquivOfSurjective hs)
  rw [quotient_dimension (RingHom.ker_isPrime _),quotient_dimension hp] at he
  exact_mod_cast he
end Atlas71.Last
end
end

/- AtlasCylinderSize71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Last
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {n i : ℕ}
local notation "B" => MvPolynomial (Fin n) k
local notation "A" => MvPolynomial (Fin (n+1)) k
variable {P : Ideal (MvPolynomial (Fin (n+1)) k)} {F : MvPolynomial (Fin (n+1)) k}
open Atlas71.Multi Koala73.Geometry Algebra
variable {I : Ideal (MvPolynomial (Fin n) k)}
variable {U : Submodule k (MvPolynomial (Fin n) k)}
local notation "tₓ" => (MvPolynomial.X (Fin.last n) : A)
variable [Infinite k]
variable {l : List (Submodule k (MvPolynomial (Fin n) k))}
def ray (k : Type) [Field k] (n : ℕ) := varied k (MvPolynomial.X (Fin.last n) :
  MvPolynomial (Fin (n+1)) k)
theorem cylinder_cut (hp : I.IsPrime) (hl : ProperList l) (hd : dim I ≤ l.length) :
    mixed I l ≤ mixed (cyl I) (ray k n :: l.map (carry (incl k n))) := by
  have ht : tₓ ∉ cyl I := by
    rw [cyl,RingHom.mem_ker,axes_t]
    exact Polynomial.X_ne_zero
  have hh : NZ (cyl I) tₓ := fun _ h => ((cylinder_prime hp).mem_or_mem h).resolve_left ht
  have h₀ : ProperList (l.map (carry (incl k n))) := by
    intro B₀ h
    obtain ⟨V,hV,rfl⟩ := List.mem_map.mp h
    exact carry_good _ (hl _ hV)
  have hx := hh.mixed_cut h₀ (by rw [cylinder_dim hp,List.length_map];omega)
    (varied_good tₓ) (Submodule.subset_span (by simp))
  rw [atZero_cut] at hx
  apply le_trans _ hx
  obtain ⟨a,ha,he⟩ := projection_degree (RingHom.ker_isPrime (atZero I)) (incl k n)
    ((atZero_dim hp).trans (congrArg dim (atZero_comap I).symm))
  have hv := he l hl ((congrArg dim (atZero_comap I)).le.trans hd)
  change _ = _ * mixed (base (RingHom.ker (atZero I))) l at hv
  rw [atZero_comap] at hv
  rw [hv]
  exact le_mul_of_one_le_left (mixed_nonneg hl hd) (by exact_mod_cast (show 1 ≤ a from ha))
theorem cylinder_bound (hp : P.IsPrime) (he : dim P = dim (base P)+1)
    (hl : ProperList l) (hd : dim (base P) ≤ l.length) :
    mixed (base P) l ≤ mixed P (ray k n :: l.map (carry (incl k n))) := by
  have h := cylinder_cut (I:=base P) (hp.comap _) hl hd
  rwa [cylinder_of_dim hp (by omega)] at h
end Atlas71.Last
end
end

/- AtlasExtraSeed71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
abbrev Ring4 := MvPolynomial (Fin 4) Ω
def retainVar (i : Fin 5) : Fin 4 → Fin 5 := ![0,1,2,i]
def projectVar (i : Fin 5) : Ring4 →ₐ[Ω] R := rename (retainVar i)
def removeOne (i : Fin 5) (P : Ideal R) := P.comap (projectVar i)
def segment (i : Fin 5) := varied Ω (MvPolynomial.X i : R)
theorem projectVar_cast (i : Fin 5) :
    (projectVar i).comp (incl Ω 3) = fromJet := by
  ext j : 1
  simp only [projectVar,incl,fromJet,AlgHom.comp_apply,MvPolynomial.rename_X]
  fin_cases j <;> rfl
theorem projectVar_s : projectVar 3 = incl Ω 4 := by
  have he : retainVar 3 = Fin.castSucc := by funext i;fin_cases i <;> rfl
  rw [projectVar,he]
theorem first_base (P : Ideal R) : removeOne 3 P = base (n:=4) P := by
  rw [removeOne,projectVar_s];rfl
theorem extra_base (P : Ideal R) (i : Fin 5) : base (n:=3) (removeOne i P) = jetIdeal P := by
  ext f
  change (projectVar i).comp (incl Ω 3) f ∈ P ↔ fromJet f ∈ P
  rw [projectVar_cast]
theorem roll_project (f : Ring4) :
    roll Ω 4 (projectVar 4 f) = Polynomial.map (incl Ω 3).toRingHom (roll Ω 3 f) := by
  let h := (roll Ω 4).toAlgHom.comp (projectVar 4)
  let h' := (Polynomial.mapAlgHom (incl Ω 3)).comp (roll Ω 3).toAlgHom
  have he : h = h' := by
    ext i : 1
    change roll Ω 4 (projectVar 4 (MvPolynomial.X i)) =
      Polynomial.map (incl Ω 3).toRingHom (roll Ω 3 (MvPolynomial.X i))
    induction i using Fin.lastCases with
    | last =>
      rw [projectVar,MvPolynomial.rename_X,roll_X,Polynomial.map_X]
      exact roll_X (n:=4)
    | cast i =>
      rw [projectVar,MvPolynomial.rename_X]
      have hh : retainVar 4 i.castSucc = i.castSucc.castSucc := by fin_cases i <;> rfl
      rw [hh,←MvPolynomial.rename_X,roll_rename,←MvPolynomial.rename_X,roll_rename,Polynomial.map_C]
      rfl
  exact AlgHom.congr_fun he f
theorem extra_t (hp : P.IsPrime) (hd : dim (removeOne 3 P) < dim P) :
    removeOne 4 P = cyl (n:=3) (jetIdeal P) := by
  rw [first_base] at hd
  have hc := cylinder_of_dim (n:=4) hp hd
  ext f
  rw [removeOne,Ideal.mem_comap,cylinder_mem]
  conv_lhs => rw [←hc]
  rw [cylinder_mem,roll_project]
  simp only [Polynomial.coeff_map,←extra_base P 3,first_base]
  rfl
theorem jet_steps (hp : P.IsPrime) (i : Fin 5) :
    dim (jetIdeal P) ≤ dim (removeOne i P) ∧ dim (removeOne i P) ≤ dim (jetIdeal P)+1 := by
  have h : (removeOne i P).IsPrime := hp.comap _
  rw [← extra_base P i]
  exact ⟨dim_pullback _ h,base_step h⟩
theorem select_seed (hp : P.IsPrime) (hd : dim (jetIdeal P) < dim P) :
    dim (removeOne 3 P) = dim (jetIdeal P)+1 ∨ dim (removeOne 4 P) = dim (jetIdeal P)+1 := by
  by_cases he : dim (removeOne 3 P) < dim P
  · right;rw [extra_t hp he,cylinder_dim (I:=jetIdeal P) (hp.comap _)]
  exact Or.inl (le_antisymm (jet_steps hp 3).2 (by omega))
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasExtraPower71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
theorem carry_ray (i : Fin 5) :
    carry (projectVar i) (ray Ω 3) = segment i := by
  simp [carry,projectVar,ray,varied,segment,Submodule.map_span]
  rfl
theorem carry_jet (i : Fin 5) :
    carry (projectVar i) (carry (incl Ω 3) jetBox) = «Y» := by
  have h : carry ((projectVar i).comp (incl Ω 3)) jetBox = «Y» := by
    rw [projectVar_cast];exact jet_box_eq
  rw [carry,carry,←Submodule.map_comp]
  exact h
theorem independent_seed (hp : P.IsPrime) (h : ¬OneLight P) (hs : i₀ = 3 ∨ i₀ = 4) :
    ∃ j, PowersFree (projectVar i₀) P p7000 j := by
  let : CharP Ω p7000 := charP_of_injective_ringHom (algebraMap BaseField Ω).injective p7000
  rcases hs with rfl | rfl
  · exact ⟨4,derivation_free hp (pderiv 4) (by rw [pderiv_X_self];exact hp.one_notMem)
      (kills_rename (f:=retainVar 3) _ (fun i => pderiv_X_of_ne (by fin_cases i <;> decide)))
      (fun _ hf => (one_free h hf).2) le_rfl⟩
  exact ⟨3,derivation_free hp (pderiv 3) (by rw [pderiv_X_self];exact hp.one_notMem)
      (kills_rename (f:=retainVar 4) _ (fun i => pderiv_X_of_ne (by fin_cases i <;> decide)))
      (fun _ hf => (one_free h hf).1) le_rfl⟩
theorem seed_deg (hp : P.IsPrime) (he : dim P = dim (jetIdeal P)+1)
    (hd : dim P = dim (removeOne i₀ P)) (hs : i₀ = 3 ∨ i₀ = 4)
    (hn : n = 1 ∨ (n = p7000 ∧ ¬ OneLight P)) :
    (n:ℚ)*deg (jetIdeal P) jetBox ≤ mixed P (segment i₀::List.replicate (dim (jetIdeal P)) «Y») := by
  have ha : ∃ a : ℕ, n ≤ a ∧ ∀ l : List (Submodule Ω Ring4), ProperList l →
      dim (removeOne i₀ P) ≤ l.length →
      mixed P (l.map (carry (projectVar i₀))) = (a:ℚ)*mixed (removeOne i₀ P) l := by
    rcases hn with rfl | ⟨rfl,hn⟩
    · exact projection_degree hp (projectVar i₀) hd
    obtain ⟨j,hj⟩ := independent_seed hp hn hs
    exact projection_floor hp _ hd hj
  obtain ⟨a,ha,hm⟩ := ha
  have hp' : (removeOne i₀ P).IsPrime := hp.comap _
  have hc := cylinder_bound (n:=3) hp' (by rw [extra_base,←hd,he])
    (ProperList.replicate jet_box_good (dim (jetIdeal P))) (by rw [extra_base,List.length_replicate])
  rw [extra_base,List.map_replicate] at hc
  have hm' := hm _ ((ProperList.replicate (carry_good (incl Ω 3) jet_box_good)
    (dim (jetIdeal P))).cons (varied_good (MvPolynomial.X (Fin.last 3) : Ring4))) (by
      rw [List.length_cons,List.length_replicate,←hd,he])
  change mixed P ((ray Ω 3::List.replicate (dim (jetIdeal P))
    (carry (incl Ω 3) jetBox)).map (carry (projectVar i₀))) = _ at hm'
  rw [List.map_cons,List.map_replicate,carry_jet,carry_ray] at hm'
  rw [hm']
  exact mul_le_mul (Nat.cast_le.mpr ha) hc (deg_nonneg jet_box_good _) (by positivity)
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasExtraFloor71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
theorem jet_simplex (hk : k ≤ 14448) : standard (Fin 3) Ω ^ k ≤ jetBox := by
  rw [standard_pow]
  intro f hf
  rw [MvPolynomial.mem_restrictTotalDegree,MvPolynomial.totalDegree] at hf
  rw [jetBox,paddedBox,boxSpace,MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have hh := (Finset.sup_le_iff.mp hf) m hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_three] at hh
  change m 0 + m 1 + m 2 ≤ 88024 ∧ m 1 + 2*m 2 ≤ 28896 ∧ _
  exact ⟨by omega,by omega,fun i => Fin.elim0 i⟩
theorem jetSimplex_power {J : Ideal JetRing} (h : standard (Fin 3) Ω ^ k ≤ jetBox) :
    (k:ℚ)^dim J * deg J (standard (Fin 3) Ω) ≤ deg J jetBox := by
  rw [←deg_pow (standard_good ..)]
  exact deg_mono _ ((standard_good ..).pow k) jet_box_good h
theorem jetMass_floor (hp : P.IsPrime) :
    (14448/88024:ℚ)^dim (jetIdeal P) ≤ jetMass P := by
  let D := standard (Fin 3) Ω
  have hh : 0 < deg (jetIdeal P) D := deg_positive
    (show (jetIdeal P).IsPrime from hp.comap _).ne_top (standard_good ..) (standard_ample _ _)
  have h : 1 ≤ deg (jetIdeal P) D := by
    unfold deg mixed at hh ⊢
    have hcast : (0:ℤ) < symbol (jetIdeal P) (List.replicate (dim (jetIdeal P)) D) := by exact_mod_cast hh
    exact_mod_cast (show (1:ℤ) ≤ symbol (jetIdeal P) (List.replicate (dim (jetIdeal P)) D) by omega)
  have he := jetSimplex_power (J:=jetIdeal P) (k:=14448) (jet_simplex le_rfl)
  rw [jetMass,div_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  push_cast at he
  exact (le_mul_of_one_le_right (by positivity) h).trans he
theorem segment_wide (hk : k ≤ 276800) (hs : i₀ = 3 ∨ i₀ = 4) : segment i₀ ^ k ≤ stageBox := by
  have hb (f : R) (a : Fin 2 → ℕ) (ha : ∀ i, a i ≤ Atlas71.Physical.Revised.limits i+1)
      (hf : f ∈ boxSpace slots Ω 0 0 a) : f ∈ stageBox := by
    obtain ⟨h₁,h₂,h₃⟩ := (box_mem slots).mp hf
    apply (box_mem slots).mpr
    exact ⟨h₁.trans (by decide),h₂.trans (by decide),fun i => (h₃ i).trans (ha i)⟩
  rcases hs with rfl | rfl
  · rw [segment,← S_varied,S,seeds_pow]
    exact fun f hf => hb f _ (by intro i;fin_cases i <;> simp [Atlas71.Physical.Revised.limits];omega) hf
  rw [segment,← T_varied,T,seeds_pow]
  exact fun f hf => hb f _ (by intro i;fin_cases i <;> simp [Atlas71.Physical.Revised.limits];omega) hf
theorem segment_mass_aux (hk : k ≤ 276800) (hs : i₀ = 3 ∨ i₀ = 4) (hd : dim P = d+1) :
    (k:ℚ)*mixed P (segment i₀::List.replicate d «Y») ≤ deg P stageBox := by
  have h₁ := ProperList.replicate jet_good d
  have h₂ : Good (segment i₀) := varied_good _
  have h₃ : Good stageBox := padded_good ..
  have hv := mixed_mono (I:=P) h₁ (by simp [hd]) (h₂.pow k) h₃ (segment_wide hk hs)
  rw [mixed_pow h₁ (by simp [hd]) h₂] at hv
  rw [deg,hd,List.replicate_succ]
  refine le_trans hv ?_
  have h₄ : ProperList [stageBox] := by simpa [ProperList] using h₃
  have hh := replicate_mono (I:=P) (n:=d) h₄ (by simp [hd]) jet_good h₃ jet_wide
  rw [mixed_perm (h₁.cons h₃) (by simp [hd]) (List.perm_append_singleton _ _).symm,
      mixed_perm ((ProperList.replicate h₃ d).cons h₃) (by simp [hd]) (List.perm_append_singleton _ _).symm]
  exact hh
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasExtraLight71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
theorem seed_price (hp : P.IsPrime) (he : dim P = dim (jetIdeal P)+1)
    (hn : n = 1 ∨ (n = p7000 ∧ ¬ OneLight P)) :
    Settlement.B*(n:ℚ)*jetMass P ≤ area5 P (dim P) := by
  have ha (i : Fin 5) (hs : i = 3 ∨ i = 4) (hd : dim (removeOne i P) = dim (jetIdeal P)+1) :
      Settlement.B*(n:ℚ)*jetMass P ≤ area5 P (dim P) := by
    have hh := (mul_le_mul_of_nonneg_left (seed_deg hp he (he.trans hd.symm) hs hn)
      (show (0:ℚ) ≤ (276800:ℕ) by norm_num)).trans (segment_mass_aux (by decide : 276800 ≤ 276800) hs he)
    push_cast at hh
    unfold Settlement.B jetMass area5
    rw [he,pow_succ]
    apply (le_div_iff₀ (by positivity)).mpr
    convert hh using 1
    field_simp
  rcases select_seed hp (by omega) with h|h
  · exact ha 3 (.inl rfl) h
  exact ha 4 (.inr rfl) h
/-- In dimension three there are two copies of the chosen segment in
the linear part of the expansion with one fixed jet factor. -/
private theorem twice_segment_aux (hu : Good U) (hv : Good V) (hd : dim P = 3)
    (e : stageBox = «Y» * U^k * V^n) (hn : 276800 ≤ n) :
    (553600:ℚ) * mixed P [V,«Y»,«Y»] ≤ deg P stageBox := by
  have hw : Good stageBox := padded_good ..
  have h₀ := mixed_mono (I:=P) (repeat_pair hw hw) hd.le jet_good hw jet_wide
  rw [deg,hd]
  refine le_trans ?_ h₀
  rw [e,full_seed jet_good (jet_good.mul (hu.pow k)) hv hd]
  have h₁ := mixed_nonneg (I:=P)
    ((repeat_pair (jet_good.mul (hu.pow k)) jet_good).cons (jet_good.mul (hu.pow k))) hd.le
  have h₂ := mixed_nonneg (I:=P) ((repeat_pair jet_good hv).cons hv) hd.le
  have h₃ := mixed_nonneg (I:=P) ((repeat_pair jet_good hv).cons hu) hd.le
  have h₄ := mixed_nonneg (I:=P) ((repeat_pair jet_good hv).cons jet_good) hd.le
  have h₅ : (553600:ℚ) ≤ 2*(n:ℚ) := by exact_mod_cast (show 553600 ≤ 2*n by omega)
  have he := mixed_perm (I:=P) ((repeat_pair jet_good jet_good).cons hv) hd.le
    ((List.Perm.swap «Y» V [«Y»]).trans ((List.Perm.swap «Y» V []).cons «Y»))
  rw [he,mixed_plus (repeat_pair jet_good hv) hd.le jet_good hu]
  linarith only [h₁,mul_nonneg (sq_nonneg (n:ℚ)) h₂,
    mul_nonneg (show 0 ≤ 2*(n:ℚ) by positivity) (mul_nonneg (Nat.cast_nonneg k) h₃),
    mul_le_mul_of_nonneg_right h₅ h₄]
private theorem twice_segment (hs : i₀ = 3 ∨ i₀ = 4) (hd : dim P = 3) :
    (553600:ℚ) * mixed P [segment i₀,«Y»,«Y»] ≤ deg P stageBox := by
  rcases hs with rfl | rfl
  · rw [segment,← S_varied]
    exact twice_segment_aux T_good S_good hd
      (show stageBox = «Y» * T^276800 * S^3120000 by rw [full_face,mul_right_comm]) (by decide)
  rw [segment,← T_varied]
  exact twice_segment_aux S_good T_good hd full_face (by decide)
theorem double_seed_price (hp : P.IsPrime) (hd : dim P = 3) (hj : dim (jetIdeal P) = 2)
    (hn : ¬ OneLight P) :
    2*Settlement.B*(p7000:ℚ)*jetMass P ≤ area5 P 3 := by
  have he : dim P = dim (jetIdeal P)+1 := by omega
  have ha (i : Fin 5) (hs : i = 3 ∨ i = 4) (h : dim (removeOne i P) = dim (jetIdeal P)+1) :
      2*Settlement.B*(p7000:ℚ)*jetMass P ≤ area5 P 3 := by
    have hs' := seed_deg hp he (he.trans h.symm) hs (.inr ⟨rfl,hn⟩)
    rw [hj] at hs'
    have h₁ := (mul_le_mul_of_nonneg_left hs' (show (0:ℚ) ≤ 553600 by norm_num)).trans
      (twice_segment hs hd)
    rw [Settlement.B,jetMass,area5,hj]
    apply (le_div_iff₀ (by norm_num)).mpr
    convert h₁ using 1
    ring
  rcases select_seed hp (by omega) with h|h
  · exact ha 3 (.inl rfl) h
  exact ha 4 (.inr rfl) h
theorem jet_dimension (hp : P.IsPrime) :
    dim (jetIdeal P) ≤ dim P ∧ dim P ≤ dim (jetIdeal P)+2 := by
  have hh := base_step (n:=4) hp
  rw [←first_base] at hh
  exact ⟨dim_pullback _ hp,by have := (jet_steps hp 3).2;omega⟩
end Iris71.Certificate.Corridor.Section
end
end
end

-- Source module RevisedEdges
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
/- AtlasGraphPower71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
theorem power_colon (h : NZ P F) (n : ℕ) :
    (P ⊔ Ideal.span {F^(n+1)}).colon {F} = P ⊔ Ideal.span {F^n} := by
  ext x
  rw [Submodule.mem_colon_singleton]
  constructor
  · intro hx
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton'.mp hv
    have hu' : x-y*F^n ∈ P := by
      apply h
      rw [show F*(x-y*F^n) = u by rw [pow_succ] at he;linear_combination -he]
      exact hu
    simpa using Submodule.add_mem_sup hu' (Ideal.mem_span_singleton'.mpr ⟨y,rfl⟩ : y*F^n ∈ Ideal.span {F^n})
  intro hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton'.mp hv
  rw [smul_eq_mul,add_mul,mul_assoc,← pow_succ]
  exact Submodule.add_mem_sup (P.mul_mem_right _ hu) (Ideal.mem_span_singleton'.mpr ⟨y,rfl⟩)
theorem power_nested (P : Ideal R) (F : R) (n : ℕ) :
    P ⊔ Ideal.span {F^(n+1)} ⊔ Ideal.span {F} = P ⊔ Ideal.span {F} := by
  rw [sup_assoc]
  congr 1
  apply sup_eq_right.mpr
  apply Ideal.span_le.mpr
  apply Set.singleton_subset_iff.mpr
  rw [pow_succ]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self F)
theorem power_lower (hf : NZ P F) (hl : ProperList L) (hd : dim P ≤ L.length+1) (hn : 0 < n) :
    (n:ℚ) * mixed (P ⊔ Ideal.span {F}) L ≤ mixed (P ⊔ Ideal.span {F^n}) L := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hh := symbol_split hl ((hf.pow (n+1)).cut_dim hd) F
    rw [power_colon hf,power_nested] at hh
    have he : mixed (P ⊔ Ideal.span {F}) L + mixed (P ⊔ Ideal.span {F^n}) L ≤
        mixed (P ⊔ Ideal.span {F^(n+1)}) L := by
      unfold mixed
      exact_mod_cast hh
    push_cast
    linarith only [he,ih]
theorem power_compare (hf : NZ P F) (hl : ProperList L) (hd : dim P ≤ L.length+1)
    (hn : 0 < n) (h : F^n-H ∈ P) (hu : Good U) (hv : H ∈ U) :
    (n:ℚ) * mixed (P ⊔ Ideal.span {F}) L ≤ mixed P (U::L) := by
  have hq : NZ P H := by
    intro x hx
    apply hf.pow n
    have hx' := P.mul_mem_right x h
    rw [sub_mul] at hx'
    simpa using P.add_mem hx' hx
  have hh : P ⊔ Ideal.span {F^n} = P ⊔ Ideal.span {H} := by
    apply le_antisymm <;> apply sup_le le_sup_left <;> apply Ideal.span_le.mpr <;>
      apply Set.singleton_subset_iff.mpr
    · simpa using Submodule.add_mem_sup h (Ideal.mem_span_singleton_self H)
    simpa using Submodule.add_mem_sup (P.neg_mem h) (Ideal.mem_span_singleton_self (F^n))
  refine (power_lower hf hl hd hn).trans ?_
  rw [hh]
  exact hq.mixed_cut hl hd hu hv
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasGraphFloor71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
theorem solid_standard (hp : P ≠ ⊤) (hd : dim P = d) :
    (14448/88024:ℚ)^d*deg P (standard (Fin 5) Ω) ≤ area5 P d := by
  have h := degree_power_sub P (full_simplex 14448 le_rfl)
  rw [hd] at h
  rw [div_pow,div_mul_eq_mul_div,area5]
  exact div_le_div_of_nonneg_right h (by positivity)
theorem solid_floor (hp : P ≠ ⊤) (hd : dim P = d) :
    (14448/88024:ℚ)^d ≤ area5 P d := by
  let D := standard (Fin 5) Ω
  have hh : 0 < deg P D := deg_positive hp (standard_good ..) (standard_ample _ _)
  have h : 1 ≤ deg P D := by
    unfold deg mixed at hh ⊢
    have hcast : (0:ℤ) < symbol P (List.replicate (dim P) D) := by exact_mod_cast hh
    exact_mod_cast (show (1:ℤ) ≤ symbol P (List.replicate (dim P) D) by omega)
  exact le_trans (le_mul_of_one_le_right (by positivity) h) (solid_standard hp hd)
def edgeCost (U : System) (P : Ideal R) (d : ℕ) :=
  mixed P (U::List.replicate d stageBox) / 88024^d
theorem edge_nn (hu : Good U) (hd : dim P = d+1) : 0 ≤ edgeCost U P d :=
  div_nonneg (mixed_nonneg ((ProperList.replicate (padded_good ..) _).cons hu) (by simp [hd]))
    (by positivity)
theorem graph_minimum (hp : P.IsPrime) (hd : dim P = d+1) (hs : Nonconstant P 3)
    (he : pEquation ∈ P) (hm : P ≤ stamp g w₀ z₀) :
    p7000*(14448/88024:ℚ)^d ≤ edgeCost T P d := by
  let F := shiftCoord 3 (point g w₀ z₀)
  let H := shiftCoord 4 (point g w₀ z₀)
  have hn : F ∉ P := hs _
  have hf : NZ P F := fun x h => (hp.mem_or_mem h).resolve_left hn
  have h₁ : P ⊔ Ideal.span {F} ≤ stamp g w₀ z₀ :=
    sup_le hm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (shiftCoord_in _ _)))
  have h₂ := stamp_prime g w₀ z₀
  obtain ⟨D₀,h₀,_⟩ := Ideal.exists_minimalPrimes_le h₁
  have h₃ : dim D₀+1 = dim P := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hn h₀
  have h₄ : dim (P ⊔ Ideal.span {F}) = d :=
    le_antisymm (hf.cut_dim hd.le) (le_trans (by omega) (dim_anti h₀.le))
  have h₅ := solid_floor (show P ⊔ Ideal.span {F} ≠ ⊤ from fun e => h₂.ne_top (top_unique (e ▸ h₁))) h₄
  have hx : F^p7000-H ∈ P := by
    let : CharP Ω p7000 := charP_of_injective_ringHom (algebraMap BaseField Ω).injective p7000
    unfold F H shiftCoord
    rw [sub_pow_char,←map_pow,←(show point g w₀ z₀ 4 = point g w₀ z₀ 3^p7000 from seeds_eq g w₀ z₀),show ∀ a b c : R, a - b - (c-b) = a-c by intros;ring]
    exact he
  have hh : H ∈ T := by
    apply T.sub_mem
    · rw [T_varied];exact Submodule.subset_span (by simp)
    exact Submodule.one_le.mpr T_good.1 (Submodule.mem_one.mpr ⟨point g w₀ z₀ 4,rfl⟩)
  have hv := power_compare hf (ProperList.replicate (show Good stageBox from padded_good ..) d)
    (by simp [hd]) (show 0 < p7000 by decide) hx T_good hh
  refine (mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg p7000)).trans ?_
  rw [area5,deg,h₄,←mul_div_assoc,edgeCost]
  exact div_le_div_of_nonneg_right hv (by positivity)
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasEdgeCost71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
theorem edge_low (hu : Good U) (hv : Good V) (h : stageBox = U*V^n) (hd : dim P = d+1) :
    ((n:ℚ)/88024) * edgeCost V P d ≤ area5 P (d+1) := by
  have hl := ProperList.replicate (show Good stageBox from padded_good ..) d
  have hv' : n*mixed P (V::List.replicate d stageBox) ≤ deg P stageBox := by
    rw [deg,hd,List.replicate_succ]
    conv_rhs => arg 2;lhs;rw [h]
    rw [mixed_plus hl (by simp [hd]) hu hv]
    exact le_add_of_nonneg_left (mixed_nonneg (hl.cons hu) (by simp [hd]))
  rw [edgeCost,area5,pow_succ]
  convert div_le_div_of_nonneg_right hv' (show (0:ℚ) ≤ 88024^d*88024 by positivity) using 1
  ring
theorem edge_t (hd : dim P = d+1) :
    Settlement.B * edgeCost T P d ≤ area5 P (d+1) := by
  have hh := edge_low (jet_good.mul (S_good.pow _)) T_good full_face hd
  push_cast at hh
  exact hh
theorem other_face : stageBox = «Y» * T^276800 * S^3120000 := by
  rw [full_face,mul_right_comm]
theorem edge_s (hd : dim P = d+1) :
    Settlement.A * edgeCost S P d ≤ area5 P (d+1) := by
  have hh := edge_low (jet_good.mul (T_good.pow _)) S_good other_face hd
  push_cast at hh
  exact hh
theorem edge_square (hp : P.IsPrime) (hd : dim P = 3) (hs : Nonconstant P 3) (hu : Good U) :
    mixed P [S,U,S] = 0 := by
  let : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
  have hm := generic_dimension slotsS hp (independent_slotsS hp hs)
  rw [hd,Fintype.card_fin] at hm
  have hj : dim (P.map (generic slotsS Ω)) ≤ 2 := by omega
  have h₁ := hu.change_system (Generic 1) (generic slotsS Ω)
  have he := mixed_pow (l:=[liftSystem (Generic 1) (generic slotsS Ω) U])
    (by simpa [ProperList] using h₁) hj (standard_good (Fin 4) (Generic 1)) 0
  rw [pow_zero,Nat.cast_zero,zero_mul] at he
  rw [mixed_perm (I:=P) ((repeat_pair hu S_good).cons S_good) hd.le ((List.Perm.swap S U []).cons S),
    mixed_slotsS hp hs (repeat_pair S_good hu) (by simp [hd]),List.map_cons,List.map_cons,
    List.map_nil,S_image,he]
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasEdgeTriple71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
theorem edge_expand (hp : P.IsPrime) (hd : dim P = 3) (hs : Nonconstant P 3)
    (hu : Good U) (n : ℕ) :
    mixed P [S,U*S^n,U*S^n] = mixed P [U,U,S] ∧
    3*n*mixed P [S,U*S^n,U*S^n] ≤ mixed P [U*S^n,U*S^n,U*S^n] := by
  have hh := hu.mul (S_good.pow n)
  have h₁ : mixed P [U,S,S] = 0 := (mixed_perm ((repeat_pair S_good S_good).cons hu) hd.le
    (List.Perm.swap S U [S])).trans (edge_square hp hd hs hu)
  have h₃ := mixed_nonneg (I:=P) ((repeat_pair hu hu).cons hu) hd.le
  rw [mixed_plus (J:=P) (repeat_pair hh hh) hd.le hu S_good,
    full_seed (J:=P) S_good hu S_good hd,full_seed (J:=P) hu hu S_good hd,h₁,
    edge_square hp hd hs S_good,edge_square hp hd hs hu]
  constructor
  · ring
  linarith only [h₃]
theorem edge_three (hp : P.IsPrime) (hd : dim P = 3) (hs : Nonconstant P 3) :
    3*Settlement.A * edgeCost S P 2 ≤ area5 P 3 ∧
    2*Settlement.B*degreeG P ≤ edgeCost S P 2 := by
  have hh := edge_expand hp hd hs (jet_good.mul (T_good.pow 276800)) 3120000
  rw [←other_face] at hh
  have hh' := hh.1
  have he := hh.2
  have hw : mixed P [«Y»*T^276800,«Y»*T^276800,S] = mixed P [S,«Y»*T^276800,«Y»*T^276800] :=
    mixed_perm ((repeat_pair (jet_good.mul (T_good.pow _)) S_good).cons
      (jet_good.mul (T_good.pow _))) hd.le
      (((List.Perm.swap S _ []).cons _).trans (List.Perm.swap S _ [_]))
  rw [hw,full_seed S_good jet_good T_good hd] at hh'
  have h₁ := mixed_nonneg (I:=P) ((repeat_pair jet_good S_good).cons jet_good) hd.le
  have h₂ := mixed_nonneg (I:=P) ((repeat_pair S_good T_good).cons T_good) hd.le
  rw [area5,deg,hd,edgeCost,degreeG,Settlement.A,Settlement.B]
  simp only [List.replicate_succ,List.replicate_zero]
  push_cast at hh' he
  constructor <;> linarith only [hh',he,h₁,h₂]
end Iris71.Certificate.Corridor.Section
end
end

set_option autoImplicit false
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
variable {b₁ m : ℕ}
local notation "whole" => AlgHom.id Ω R

open MvPolynomial (aeval)
open Iris71.Height
variable {v : K}

theorem stamp_le_of_coord (h : ∀ i, shiftCoord i (point g w₀ v) ∈ J) :
    stamp g w₀ v ≤ J := by
  have he : Ideal.Quotient.mkₐ Ω J =
      (Algebra.ofId Ω (R ⧸ J)).comp (aeval (R:=Ω) (point g w₀ v)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X]
    exact Ideal.Quotient.eq.mpr (h i)
  intro F hF
  change aeval (R:=Ω) (point g w₀ v) F = 0 at hF
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [←Ideal.Quotient.mkₐ_eq_mk Ω,he,AlgHom.comp_apply,hF,map_zero]

theorem two_coords (hp : P.IsPrime) (hd : dim P = 2)
    (hz : P ≤ stamp g w₀ v) :
    ∃ i ≠ (2:Fin 5), shiftCoord i (point g w₀ v) ∉ P := by
  by_contra! h
  let F := shiftCoord 2 (point g w₀ v)
  have hm : stamp g w₀ v ≤ P ⊔ Ideal.span {F} := by
    apply stamp_le_of_coord
    intro i
    by_cases hi : i = 2
    · subst i
      exact (le_sup_right : Ideal.span {F} ≤ P ⊔ Ideal.span {F})
        (Ideal.subset_span (Set.mem_singleton _))
    exact (le_sup_left : P ≤ P ⊔ Ideal.span {F}) (h i hi)
  have hu : P ⊔ Ideal.span {F} ≤ stamp g w₀ v :=
    sup_le hz (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (shiftCoord_in _ _)))
  have hn : F ∉ P := by
    intro ha
    have h₀ := dim_anti (hm.trans (sup_le le_rfl
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha))))
    rw [stamp_dim] at h₀
    omega
  have h₂ := stamp_prime g w₀ v
  obtain ⟨D₀,h₀,_⟩ := Ideal.exists_minimalPrimes_le hu
  have h₃ : dim D₀+1 = dim P :=
    MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hn h₀
  have h₄ := dim_anti (hm.trans h₀.le)
  rw [stamp_dim] at h₄
  omega

theorem strong_axis (i : Fin 5) (hi : i ≠ 2) (y : Fin 5 → Ω) (r : ℕ) (hr : r ≤ 28896) :
    shiftCoord i y ^ r ∈ stageBox := by
  have hh : (varied Ω (MvPolynomial.X i : R)) ^ r ≤ stageBox := by
    apply varied_le
    intro n hn
    rw [stageBox,paddedBox,boxSpace,MvPolynomial.mem_restrictSupport_iff,
      MvPolynomial.support_X_pow]
    intro m hm
    simp only [Finset.mem_coe,Finset.mem_singleton] at hm
    subst m
    let u := Finsupp.single i n
    change u 0 + u 1 + u 2 ≤ 88024 ∧ u 1 + 2*u 2 ≤ 28896 ∧ _
    have h₀ (j : Fin 5) : u j ≤ n := by
      rw [show u = Finsupp.single i n from rfl,Finsupp.single_apply]
      split <;> omega
    have hz : u 2 = 0 := Finsupp.single_eq_of_ne hi.symm
    refine ⟨by have := h₀ 0; have := h₀ 1; omega,by have := h₀ 1; omega,?_⟩
    intro k
    fin_cases k
    · change u 3 ≤ 3120000; exact (h₀ _).trans (by omega)
    change u 4 ≤ 276800; exact (h₀ _).trans (by omega)
  refine hh (Submodule.pow_mem_pow _ ?_ r)
  refine Submodule.sub_mem _ (varied_var _) ?_
  exact Submodule.one_le.mpr (varied_good _).1 (Submodule.mem_one.mpr ⟨y i,rfl⟩)

theorem marked_surface (hp : P.IsPrime) (hd : dim P = 2) (hz : P ≤ stamp g w₀ v) :
    (28896*14448:ℚ) ≤ mixed P (List.replicate 2 stageBox) := by
  obtain ⟨i,hi,hn⟩ := two_coords hp hd hz
  let F := shiftCoord i (point g w₀ v)
  have hf : NZ P F := fun x h => (hp.mem_or_mem h).resolve_left hn
  have h₁ : P ⊔ Ideal.span {F} ≤ stamp g w₀ v :=
    sup_le hz (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (shiftCoord_in _ _)))
  have h₂ := stamp_prime g w₀ v
  obtain ⟨D₀,h₀,_⟩ := Ideal.exists_minimalPrimes_le h₁
  have h₃ : dim D₀+1 = dim P :=
    MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hn h₀
  have h₄ : dim (P ⊔ Ideal.span {F}) = 1 :=
    le_antisymm (hf.cut_dim hd.le) (le_trans (by omega) (dim_anti h₀.le))
  have h₅ := solid_floor (show P ⊔ Ideal.span {F} ≠ ⊤ from fun e => h₂.ne_top (top_unique (e ▸ h₁))) h₄
  have hx (r : ℕ) (hr : 0 < r) (hr' : r ≤ 28896) :=
    power_compare hf (ProperList.replicate (show Good stageBox from padded_good ..) 1)
      (by simp [hd]) hr (show F^r-F^r ∈ P from by rw [sub_self];exact zero_mem _)
      (show Good stageBox from padded_good ..) (strong_axis i hi (point g w₀ v) r hr')
  have hv := hx 28896 (by decide) le_rfl
  rw [area5,deg,h₄] at h₅
  norm_num [List.replicate_succ] at hv h₅ ⊢
  linarith only [hv,h₅]
end Iris71.Certificate.Corridor.Section
end
end
/- AtlasSeedSingle71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
theorem single_s (hz : On g w₀ J Γ) (hv : ¬ Nonconstant J 3) :
    (Γ.card:ℚ) ≤ 1 := by
  obtain ⟨c,hc⟩ := not_forall_not.mp hv
  have he (z : K) (hx : z ∈ Γ) : point g w₀ z 3 = c := by
    simpa only [map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
      Algebra.algebraMap_self_apply] using hz z hx _ hc
  suffices Γ.card ≤ 1 by exact_mod_cast this
  exact Finset.card_le_one.mpr fun x hx y hy =>
    seed_injective g w₀ ((he x hx).trans (he y hy).symm)
theorem single_t (hz : On g w₀ J Γ) (hv : ¬ Nonconstant J 4) :
    (Γ.card:ℚ) ≤ 1 := by
  let : CharP Ω p7000 := charP_of_injective_ringHom (algebraMap BaseField Ω).injective p7000
  obtain ⟨c,hc⟩ := not_forall_not.mp hv
  have he (z : K) (hx : z ∈ Γ) : point g w₀ z 3^p7000 = c := by
    rw [←(show point g w₀ z 4 = point g w₀ z 3^p7000 from seeds_eq g w₀ z)]
    simpa only [map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
      Algebra.algebraMap_self_apply] using hz z hx _ hc
  suffices Γ.card ≤ 1 by exact_mod_cast this
  exact Finset.card_le_one.mpr fun x hx y hy => seed_injective g w₀
    (frobenius_inj Ω p7000 ((he x hx).trans (he y hy).symm))
theorem seed_rise (hp : P.IsPrime) (hj : J.IsPrime) (hi : P ≤ J)
    (hd : seedIdeal P ≠ ⊥) (hf : pEquation ∉ P) (hg : pEquation ∈ J) :
    dim (seedIdeal J) = 0 := by
  let f : MvPolynomial (Fin 2) Ω := MvPolynomial.X 0^p7000 - MvPolynomial.X 1
  have he (D₀ : Ideal R) : f ∈ seedIdeal D₀ ↔ pEquation ∈ D₀ := by
    rw [seedIdeal,Ideal.mem_comap]
    unfold f
    rw [map_sub,map_pow,MvPolynomial.rename_X,MvPolynomial.rename_X]
    rfl
  have hs : seedIdeal P < seedIdeal J :=
    lt_of_le_not_ge (Ideal.comap_mono hi) fun h => hf ((he P).mp (h ((he J).mpr hg)))
  have ht : (seedIdeal P).IsPrime := hp.comap _
  have hu := dim_strict ht hs (show (seedIdeal J).IsPrime from hj.comap _).ne_top
  have hv := dim_strict (show (⊥ : Ideal (MvPolynomial (Fin 2) Ω)).IsPrime from inferInstance)
    (bot_lt_iff_ne_bot.mpr hd) ht.ne_top
  rw [dim_zero_ideal,Fintype.card_fin] at hv
  omega
theorem seed_constant (hj : J.IsPrime) (hd : dim (seedIdeal J) = 0)
    (hm : J ≤ stamp g w₀ z₀) : ¬ Nonconstant J 3 := by
  have ht : (seedIdeal J).IsPrime := hj.comap _
  have hs : (seedIdeal (stamp g w₀ z₀)).IsPrime := (stamp_prime ..).comap _
  have he := prime_eq_of_dim ht hs.ne_top (Ideal.comap_mono hm) (by rw [hd];exact Nat.zero_le _)
  let f : MvPolynomial (Fin 2) Ω := MvPolynomial.X 0 - MvPolynomial.C (point g w₀ z₀ 3)
  have hv (D₀ : Ideal R) : f ∈ seedIdeal D₀ ↔ shiftCoord 3 (point g w₀ z₀) ∈ D₀ := by
    rw [seedIdeal,Ideal.mem_comap]
    unfold f
    rw [map_sub,MvPolynomial.rename_X,MvPolynomial.rename_C]
    rfl
  exact fun h => h _ ((hv J).mp (he.symm ▸ (hv _).mpr (shiftCoord_in _ _)))
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasSeedCount71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
theorem edge_charge (hp : P.IsPrime) (hd : dim P = d+1) (hi : seedIdeal P ≠ ⊥)
    (hf : pEquation ∉ P) (hz : On g w₀ P Γ) :
    (14448/88024:ℚ)^d * Γ.card ≤ p7000*edgeCost S P d + edgeCost T P d := by
  obtain ⟨D₀,hq⟩ := proper_cut hp hf hd
  have hh := div_sum hq hp hd hf hz (fun z _ => pEquation_zero g w₀ z)
    (show (0:ℚ) ≤ 14448^d by positivity) (price:=fun J => mixed J (List.replicate d stageBox))
    (by
      intro J hJ δ hδ hv
      obtain ⟨hj,hle,hf',hd'⟩ := hq.has J hJ
      have ho : (δ.card:ℚ) ≤ 1 := by
        rcases δ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
        · simp
        exact single_s hv (seed_constant hj (seed_rise hp hj hle hi hf hf')
          (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h => hv z hz' _ h))
      have he := area5_floor hj hd'
      rw [div_pow,area5,deg,hd'] at he
      exact (mul_le_of_le_one_right (by positivity) ho).trans
        ((div_le_div_iff_of_pos_right (by positivity)).mp he))
  have hl := ProperList.replicate (show Good stageBox from padded_good ..) d
  have hk (n : ℕ) {D : List (Ideal R)}
      (q : Divisor P (MvPolynomial.X 3 ^ n - MvPolynomial.X 4) d D) :
      (D.map (fun J => mixed J (List.replicate d stageBox))).sum ≤
      n*mixed P (S::List.replicate d stageBox) + mixed P (T::List.replicate d stageBox) := by
    have he := q.globals _ _ hl (by simp) ((S_good.pow n).mul T_good) (graph_member n)
    rw [mixed_mul hl (by simp [hd]) (S_good.pow n) T_good,mixed_pow hl (by simp [hd]) S_good] at he
    exact he
  rw [edgeCost,edgeCost,div_pow,div_mul_eq_mul_div,←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right (hh.trans (hk p7000 hq)) (by positivity)
theorem surface_charge (hp : P.IsPrime) (hd : dim P = 2+1) (hi : seedIdeal P ≠ ⊥)
    (hf : pEquation ∉ P) (hz : On g w₀ P Γ) :
    ((28896*14448:ℚ)/88024^2) * Γ.card ≤ p7000*edgeCost S P 2 + edgeCost T P 2 := by
  obtain ⟨D₀,hq⟩ := proper_cut hp hf hd
  have hh := div_sum hq hp hd hf hz (fun z _ => pEquation_zero g w₀ z)
    (show (0:ℚ) ≤ 28896*14448 by positivity) (price:=fun J => mixed J (List.replicate 2 stageBox))
    (by
      intro J hJ δ hδ hv
      obtain ⟨hj,hle,hf',hd'⟩ := hq.has J hJ
      rcases δ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
      · have he := area5_floor hj hd'
        rw [div_pow,area5,deg,hd'] at he
        rw [Finset.card_empty,Nat.cast_zero,mul_zero]
        exact le_trans (by positivity) ((div_le_div_iff_of_pos_right (by positivity)).mp he)
      have ho := single_s hv (seed_constant hj (seed_rise hp hj hle hi hf hf')
          (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h => hv z hz' _ h))
      have he := marked_surface hj hd' (g:=g) (w₀:=w₀) (v:=z) (fun _ h => hv z hz' _ h)
      exact (mul_le_of_le_one_right (show (0:ℚ) ≤ 28896*14448 by positivity) ho).trans he)
  have hl := ProperList.replicate (show Good stageBox from padded_good ..) 2
  have hk (n : ℕ) {D : List (Ideal R)}
      (q : Divisor P (MvPolynomial.X 3 ^ n - MvPolynomial.X 4) 2 D) :
      (D.map (fun J => mixed J (List.replicate 2 stageBox))).sum ≤
      n*mixed P (S::List.replicate 2 stageBox) + mixed P (T::List.replicate 2 stageBox) := by
    have he := q.globals _ _ hl (by simp) ((S_good.pow n).mul T_good) (graph_member n)
    rw [mixed_mul hl (by simp [hd]) (S_good.pow n) T_good,mixed_pow hl (by simp [hd]) S_good] at he
    exact he
  rw [edgeCost,edgeCost,div_mul_eq_mul_div,←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right (hh.trans (hk p7000 hq)) (by positivity)
end Iris71.Certificate.Corridor.Section
end
end
end
