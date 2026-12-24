-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Estuary023

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/- Polytope71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Tile71
open MvPolynomial Finset Filter
open scoped Classical
abbrev J := Fin 4
abbrev Vec := J →₀ ℕ
variable {n a b c d : ℕ}
def vec (a b c d : ℕ) : Vec := Finsupp.equivFunOnFinite.symm ![a,b,c,d]
theorem deg (x : Vec) : x.degree = x 0 + x 1 + x 2 + x 3 := by
  rw [Finsupp.degree_eq_sum]
  simp [J,Fin.sum_univ_succ]
  omega
theorem wt (x : Vec) : Finsupp.weight Fin.val x = x 1+2*x 2+3*x 3 := by
  rw [Finsupp.weight_eq_sum]
  simp [J,Fin.sum_univ_succ,smul_eq_mul]
  omega
theorem eta (x : Vec) : vec (x 0) (x 1) (x 2) (x 3) = x := by
  ext i
  fin_cases i <;> rfl
def Box (n : ℕ) (x : Vec) : Prop :=
  x.degree ≤ 8*n ∧ Finsupp.weight Fin.val x ≤ 6*n
abbrev Exps (n : ℕ) := {x : Vec // Box n x}
abbrev Small (n : ℕ) := ↥(Finsupp.degreeLEFinset J n)
def spot (n a b c d : ℕ) (h : a+b+c+d ≤ n) : Small n :=
  ⟨vec a b c d,Finsupp.mem_degreeLEFinset.mpr (by rw [deg];exact h)⟩
def recover (i : Fin 21) (x : Vec) : ℕ × ℕ × ℕ × ℕ :=
  if i.val < 2 then (2*x 3 + i.val,x 0+x 3,x 1,x 2)
  else if i.val < 7 then (2*x 0+5*x 3+(i.val-2),x 0,x 1+x 3,x 2)
  else if i.val < 13 then (2*x 0+5*x 1+6*x 3+(i.val-7),x 0,x 1,x 2+x 3)
  else (2*x 0+5*x 1+6*x 2+8*x 3+(i.val-13),x 0,x 1,x 2)
theorem split_card (h : b+c+d ≤ n) (hc : a+6*b+3*c+2*d ≤ 8*n) :
    ∃ (i : Fin 21) (x : Small n), recover i x = (a,b,c,d) := by
  by_cases h₁ : a ≤ 2*b
  · refine ⟨⟨a%2,by omega⟩,spot n (b-a/2) c d (a/2) (by omega),?_⟩
    rw [recover,ite_eq_left (by dsimp;omega)]
    change (2*(a/2)+a%2,b-a/2+a/2,c,d) = _
    simp only [Prod.mk.injEq];repeat' first | rfl | constructor | omega
  by_cases h₂ : a ≤ 2*b+5*c
  · let r := a-2*b
    refine ⟨⟨2+r%5,by omega⟩,spot n b (c-r/5) d (r/5) (by dsimp [r];omega),?_⟩
    rw [recover,ite_eq_right (by dsimp;omega),ite_eq_left (by dsimp;omega)]
    change (2*b+5*(r/5)+(2+r%5-2),b,c-r/5+r/5,d) = _
    simp only [Prod.mk.injEq,r];repeat' first | rfl | constructor | omega
  by_cases h₃ : a ≤ 2*b+5*c+6*d
  · let r := a-2*b-5*c
    refine ⟨⟨7+r%6,by omega⟩,spot n b c (d-r/6) (r/6) (by dsimp [r];omega),?_⟩
    rw [recover,ite_eq_right (by dsimp;omega),ite_eq_right (by dsimp;omega),ite_eq_left (by dsimp;omega)]
    change (2*b+5*c+6*(r/6)+(7+r%6-7),b,c,d-r/6+r/6) = _
    simp only [Prod.mk.injEq,r];repeat' first | rfl | constructor | omega
  let r := a-2*b-5*c-6*d
  refine ⟨⟨13+r%8,by omega⟩,spot n b c d (r/8) (by dsimp [r];omega),?_⟩
  rw [recover,ite_eq_right (by dsimp;omega),ite_eq_right (by dsimp;omega),ite_eq_right (by dsimp;omega)]
  change (2*b+5*c+6*d+8*(r/8)+(13+r%8-13),b,c,d) = _
  simp only [Prod.mk.injEq,r];repeat' first | rfl | constructor | omega
abbrev Code (n : ℕ) := Fin 6 × Fin 3 × Fin 2 × Fin 21 × Small n
def decode (v : Code n) : Vec :=
  let r := recover v.2.2.2.1 v.2.2.2.2
  vec r.1 (6*r.2.1+v.1.val) (3*r.2.2.1+v.2.1.val) (2*r.2.2.2+v.2.2.1.val)
theorem covers (x : Exps n) : ∃ v : Code n, decode v = x.val := by
  have ⟨h,g⟩ := x.property
  rw [deg] at h
  rw [wt] at g
  obtain ⟨i,y,he⟩ := split_card (a:=x.val 0) (n:=n) (b:=x.val 1/6)
    (c:=x.val 2/3) (d:=x.val 3/2) (by omega) (by omega)
  refine ⟨(⟨x.val 1%6,by omega⟩,⟨x.val 2%3,by omega⟩,⟨x.val 3%2,by omega⟩,i,y),?_⟩
  simp only [decode,he,Nat.div_add_mod,eta]
instance : Fintype (Exps n) := by
  choose f hf using covers (n:=n)
  exact Fintype.ofInjective f (fun x y e => Subtype.ext ((hf x).symm.trans ((congrArg decode e).trans (hf y))))
theorem size (n : ℕ) :
    Fintype.card (Exps n) ≤ 756 * (n+4).choose 4 := by
  choose f hf using covers (n:=n)
  have hi : Function.Injective f := fun x y e => Subtype.ext ((hf x).symm.trans ((congrArg decode e).trans (hf y)))
  apply (Fintype.card_le_of_injective f hi).trans
  simp [Code,Small,J,Finsupp.card_degreeLEFinset]
  <;> omega
end Koala73.Geometry.Tile71
end
end

/- PolyPack71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Tile71
open MvPolynomial Finset
open scoped Classical
variable {a b c d n : ℕ}
theorem portion (h : b+2*c+3*d ≤ 6*(n+1)) :
    ∃ r s t : ℕ, r ≤ b ∧ s ≤ c ∧ t ≤ d ∧ r+2*s+3*t ≤ 6 ∧
      b-r+2*(c-s)+3*(d-t) ≤ 6*n := by
  by_cases h₀ : b+2*c+3*d ≤ 6
  · exact ⟨b,c,d,by omega⟩
  by_cases h₁ : 2 ≤ d
  · exact ⟨0,0,2,by omega⟩
  by_cases h₂ : 3 ≤ c
  · exact ⟨0,3,0,by omega⟩
  by_cases h₃ : 6 ≤ b
  · exact ⟨6,0,0,by omega⟩
  by_cases h₄ : 1 ≤ d ∧ 3 ≤ b
  · exact ⟨3,0,1,by omega⟩
  by_cases h₅ : 2 ≤ c ∧ 2 ≤ b
  · exact ⟨2,2,0,by omega⟩
  by_cases h₆ : 1 ≤ c ∧ 4 ≤ b
  · exact ⟨4,1,0,by omega⟩
  exact ⟨0,0,1,by omega⟩
theorem split {x : Vec} (h : Box (n+1) x) :
    ∃ u v : Vec, x = u+v ∧ Box n u ∧ Box 1 v := by
  obtain ⟨hu,hv⟩ := h
  rw [deg] at hu
  rw [wt] at hv
  obtain ⟨r,s,t,hr,hs,ht,hi,hj⟩ := portion hv
  let q := min (x 0) (8-r-s-t)
  refine ⟨vec (x 0-q) (x 1-r) (x 2-s) (x 3-t),vec q r s t,?_,?_,?_⟩
  · ext i
    fin_cases i
    · change x 0 = x 0-q+q
      unfold q;omega
    · change x 1 = x 1-r+r
      omega
    · change x 2 = x 2-s+s
      omega
    · change x 3 = x 3-t+t
      omega
  · rw [Box,deg,wt]
    refine ⟨?_,hj⟩
    change x 0-q+(x 1-r)+(x 2-s)+(x 3-t) ≤ 8*n
    unfold q;omega
  · rw [Box,deg,wt]
    refine ⟨?_,hi⟩
    change q+r+s+t ≤ 8
    unfold q;omega
end Koala73.Geometry.Tile71
end
end

/- PolyMap71 -/
section
/- The affine chart proof is adapted from the 73-bit Segre modules. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Tile71
open MvPolynomial Finset Filter
open scoped Classical
variable {k : Type*} [Field k]
local notation "R" => MvPolynomial J k
variable {m n : ℕ}
abbrev Corners := Exps 1
def tileUnit (j : J) : Corners := ⟨Finsupp.single j 1,by
  rw [Box,Finsupp.degree_single,Finsupp.weight_single,one_smul]
  exact ⟨by decide,by have := j.isLt;change j.val < 4 at this;omega⟩⟩
def tile : MvPolynomial (Corners) k →ₐ[k] R :=
  aeval (fun a => monomial a.val 1)
def tilePoint (x : J → k) : Corners → k :=
  fun i => eval x (monomial i.val 1)
theorem tile_X (i : Corners) :
    tile («X» i : MvPolynomial (Corners) k) = monomial i.val 1 := by simp [tile]
theorem tile_unit (j : J) : tile («X» (tileUnit j) : MvPolynomial (Corners) k) = «X» j := by
  rw [tile_X]; rfl
@[simp] theorem tile_coord (x : J → k) (j : J) : tilePoint x (tileUnit j) = x j :=
  by change eval x («X» j) = _; rw [eval_X]
theorem tilePoint_inj : Function.Injective (tilePoint (k := k)) := by
  intro x y h
  exact funext fun j => by simpa using congrFun h (tileUnit j)
theorem tile_eval (x : J → k) (Q : MvPolynomial (Corners) k) :
    eval (tilePoint x) Q = eval x (tile Q) := by
  have he : (aeval (tilePoint x) : MvPolynomial (Corners) k →ₐ[k] k) = (aeval x).comp (tile (k := k)) := by
    ext i; rw [aeval_X,AlgHom.comp_apply,tile_X,aeval_eq_eval]; rfl
  simpa only [aeval_eq_eval, AlgHom.comp_apply] using DFunLike.congr_fun he Q
theorem tile_surj : Function.Surjective (tile (k := k)) := by
  have he : (tile (k := k)).comp (rename (tileUnit)) = AlgHom.id k R := by
    ext i
    rw [AlgHom.comp_apply,rename_X,tile_unit,AlgHom.id_apply]
  exact fun g => ⟨_,DFunLike.congr_fun he g⟩
theorem tile_monomial {a : J →₀ ℕ} (ha : Box n a) (c : k) :
    ∃ Q : MvPolynomial (Corners) k, Q.totalDegree ≤ n ∧ tile Q = monomial a c := by
  induction n generalizing a with
  | zero =>
    have he : a = 0 := by
      exact (Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero ha.1)
    subst a
    exact ⟨C c,by simp, by simp [monomial_zero']⟩
  | succ n ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := split ha
    obtain ⟨Q,hq,he⟩ := ih hu
    refine ⟨Q * «X» ⟨v,hv⟩, (totalDegree_mul _ _).trans
      (Nat.add_le_add hq (totalDegree_X _).le),?_⟩
    rw [map_mul,tile_X,he,monomial_mul_monomial,mul_one]
theorem tile_lift {p : R} (ht : WeightCap (fun _ => 1) (8*n) p) (hw : WeightCap Fin.val (6*n) p) :
    ∃ Q : MvPolynomial Corners k, Q.totalDegree ≤ n ∧ tile Q = p := by
  choose f hf he using fun a : ↥p.support => tile_monomial (n := n) (a := a.val)
    ⟨by rw [Finsupp.degree_eq_weight_one];exact ht _ a.property, hw _ a.property⟩ (p.coeff a.val)
  refine ⟨∑ a, f a,totalDegree_finsetSum_le (fun i _ => hf i),?_⟩
  rw [map_sum]
  simp_rw [he]
  exact (sum_attach p.support (fun a => monomial a (p.coeff a))).trans (as_sum p).symm
theorem tile_weight {Q : MvPolynomial Corners k} (hq : Q.totalDegree ≤ n) {w : J → ℕ} {c : ℕ}
    (ht : ∀ j : Corners, Finsupp.weight w j.val ≤ c) :
    WeightCap w (c*n) (tile Q) := by
  rw [as_sum Q,map_sum]
  refine WeightCap.sum fun a ha => ?_
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,map_prod,show tile (C (Q.coeff a)) = C (Q.coeff a) from tile.commutes _]
  apply WeightCap.scal
  have hb : Finsupp.degree a ≤ n := (le_totalDegree ha).trans hq
  rw [Finsupp.degree_eq_sum] at hb
  suffices hw : ∀ S : Finset Corners,
      WeightCap w (c*(∑ j ∈ S, a j)) (∏ j ∈ S, tile («X» j ^ a j : MvPolynomial Corners k)) from
    (hw _).mono (Nat.mul_le_mul_left _ hb)
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty,mul_zero]; exact WeightCap.one
  | @insert j S hj ih =>
    rw [sum_insert hj,prod_insert hj,map_pow,tile_X,mul_add]
    have hw : WeightCap w c (monomial j.val (1:k)) := by
      intro e he
      rw [mem_singleton.mp (support_monomial_subset he)]
      exact ht j
    exact ((hw.pow _).mono (by simp [mul_comm])).mul ih
end Koala73.Geometry.Tile71
end
end

/- PolyGraph71 -/
section
/- The affine chart proof is adapted from the 73-bit Segre modules. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Tile71
open MvPolynomial Finset Filter
open scoped Classical
variable {k : Type*} [Field k]
local notation "R" => MvPolynomial J k
variable {m n : ℕ}
def torus (k : Type*) [Field k] := RingHom.ker (tile (k := k))
theorem torus_dim : dim (torus k) = Nat.card J := by
  let g : MvPolynomial (Corners) k ⧸ torus k →ₐ[k] R ⧸ (⊥ : Ideal R) :=
    Ideal.quotientMapₐ ⊥ (tile) (by
      intro p hp; exact RingHom.mem_ker.mp hp)
  have he (p) : g (Ideal.Quotient.mk (torus k) p) = Ideal.Quotient.mk ⊥ (tile p) := rfl
  rw [← natDegree_affineHilbertPolynomial_bot (k := k)]
  apply (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
  · apply RingHom.Finite.of_surjective
    intro a
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y,rfl⟩ := tile_surj x
    exact ⟨_, he y⟩
  · intro x y h
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [he,he,Ideal.Quotient.eq] at h
    rw [Ideal.Quotient.eq,torus,RingHom.mem_ker,map_sub]
    exact h
theorem torus_hf (N : ℕ) :
    affineHilbertFunction (torus k) N ≤
      756 * (N+4).choose 4 := by
  let V := quotientDegreeLE (torus k) N
  let e := Ideal.quotientKerAlgEquivOfSurjective (tile_surj (k := k))
  let h : V →ₗ[k] R := e.toAlgHom.toLinearMap.comp V.subtype
  let f : V →ₗ[k] (Exps N → k) :=
    LinearMap.pi fun i => (lcoeff k i.val).comp h
  have hi : Function.Injective f := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    obtain ⟨p,hp,he⟩ := mem_quotientDegreeLE.mp x.property
    have hv : h x = tile p := by
      change e x.val = tile p
      rw [← he]
      exact Ideal.quotientKerAlgEquivOfSurjective_mk _ _
    have hz : h x = 0 := by
      by_contra! hn
      obtain ⟨a,ha⟩ := support_nonempty.mpr hn
      have ht : Box N a := by
        rw [hv] at ha
        refine ⟨?_,?_⟩
        · rw [Finsupp.degree_eq_weight_one]
          exact tile_weight hp (w:=fun _ => 1) (fun j => by rw [←Finsupp.degree_eq_weight_one];exact j.property.1) a ha
        · exact tile_weight hp (w:=Fin.val) (fun j => j.property.2) a ha
      exact mem_support_iff.mp ha (congrFun hx (⟨a,ht⟩ : Exps N))
    apply Subtype.ext
    exact e.injective (hz.trans (map_zero e).symm)
  have hc := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi] at hc
  exact hc.trans (size N)
theorem torus_thick (x : J → k) (N : ℕ) :
    thick (tilePoint x) N ≤ (thick x N).comap (tile) := by
  have hm : (thick (tilePoint x) 1).map (tile) ≤ thick x 1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    change tile p ∈ thick x 1
    rw [thick_one,aeval_eq_eval,←tile_eval,←aeval_eq_eval]
    exact thick_one.mp hp
  rw [← Ideal.map_le_iff_le_comap,thick_eq_pow,thick_eq_pow x,Ideal.map_pow]
  exact Ideal.pow_right_mono hm _
theorem torus_local (x : J → k) (N : ℕ) :
    affineHilbertFunction (⊥ : Ideal R) N ≤ localSize (torus k) (tilePoint x) N := by
  let J := torus k ⊔ thick (tilePoint x) (N+1)
  let g : MvPolynomial (Corners) k ⧸ J →ₐ[k] R ⧸ thick x (N+1) :=
    Ideal.quotientMapₐ _ (tile) (sup_le (by
      intro p hp
      rw [Ideal.mem_comap]
      rw [RingHom.mem_ker.mp hp]
      exact Ideal.zero_mem _) (torus_thick _ _))
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q,rfl⟩ := tile_surj p
    exact ⟨Ideal.Quotient.mk J q,rfl⟩
  exact (thick_equiv x N).some.finrank_eq.le.trans
    (LinearMap.finrank_le_finrank_of_surjective (f := g.toLinearMap) hg)
theorem torus_volume (T : Finset (J → k)) (N : ℕ) :
    T.card * affineHilbertFunction (⊥ : Ideal R) N ≤
      volume (torus k) (T.image (tilePoint)) N := by
  rw [volume,sum_image (tilePoint_inj).injOn]
  simpa using sum_le_sum (s := T) fun x _ => torus_local x N
end Koala73.Geometry.Tile71
end
end

/- PolyMass71 -/
section
/- The affine chart proof is adapted from the 73-bit Segre modules. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Tile71
open MvPolynomial Finset Filter
open scoped Classical
variable {k : Type*} [Field k]
local notation "R" => MvPolynomial J k
variable {m n : ℕ}
variable {p : ℕ → ℚ}
theorem tile_leading  :
    (affineHilbertPolynomial (torus k)).leadingCoeff ≤
      756 * (affineHilbertPolynomial (⊥ : Ideal (MvPolynomial J k))).leadingCoeff := by
  let A := torus k
  let H := affineHilbertPolynomial (⊥ : Ideal R)
  let f := Polynomial.C (756 : ℚ) * H
  have hd : dim A = H.natDegree :=
    (torus_dim).trans natDegree_affineHilbertPolynomial_bot.symm
  have hf : f.natDegree ≤ dim A := (Polynomial.natDegree_C_mul_le _ _).trans_eq hd.symm
  by_contra! hh
  have ht : f.coeff (dim A) < (affineHilbertPolynomial A).coeff (dim A) := by
    rw [Polynomial.coeff_C_mul,congrArg H.coeff hd]
    exact hh
  obtain ⟨n,hn,he,hg⟩ := ((cap_lower hf le_rfl ht).and
    ((eventually_eval_affineHilbertPolynomial (⊥ : Ideal R)).and
      (eventually_eval_affineHilbertPolynomial A))).exists
  rw [hg,Polynomial.eval_mul,Polynomial.eval_C,show H = _ from rfl,he] at hn
  have hv := torus_hf (k := k) n
  have hc : affineHilbertFunction A n ≤ 756 * affineHilbertFunction (⊥ : Ideal R) n := by
    rw [affineHilbertFunction_bot]
    simpa [J] using hv
  exact hn.not_ge (by exact_mod_cast hc)
theorem tile_large  {T : Finset (J → k)}
    (hp : ∀ n, 0 < p n) (ht : p (Nat.card J) * 756 < (T.card : ℚ)) :
    ¬ Low p (T.image (tilePoint)) (torus k) := by
  rintro ⟨Q,hq,hc,he⟩
  let H := affineHilbertPolynomial (⊥ : Ideal R)
  let M := Polynomial.C (T.card : ℚ) * H
  have hd : dim (torus k) = H.natDegree :=
    (torus_dim).trans natDegree_affineHilbertPolynomial_bot.symm
  have hm : M.natDegree ≤ dim (torus k) := (Polynomial.natDegree_C_mul_le _ _).trans_eq hd.symm
  have hh : Q.coeff (dim (torus k)) < M.coeff (dim (torus k)) := by
    refine hc.trans_lt ?_
    rw [rate,Polynomial.coeff_C_mul,torus_dim]
    refine (mul_le_mul_of_nonneg_left (tile_leading (k := k)) (hp _).le).trans_lt ?_
    rw [←mul_assoc,←natDegree_affineHilbertPolynomial_bot (σ := J) (k := k)]
    exact mul_lt_mul_of_pos_right (by rwa [natDegree_affineHilbertPolynomial_bot])
      (leadingCoeff_affineHilbertPolynomial_pos bot_ne_top)
  obtain ⟨n,h₁,h₂,h₃⟩ := (he.and ((cap_lower hq hm hh).and
    (eventually_eval_affineHilbertPolynomial (⊥ : Ideal R)))).exists
  apply (not_lt_of_ge h₁)
  rw [Polynomial.eval_mul,Polynomial.eval_C,show H = _ from rfl,h₃] at h₂
  exact h₂.trans_le (by exact_mod_cast torus_volume T n)
theorem tile_choose  {T : Finset (J → k)}
    (hz : p 0 = 1) (hp : ∀ n, 0 < p n) (ht : p (Nat.card J) * 756 < (T.card : ℚ)) :
    ∃ P, Selected p (T.image (tilePoint)) P ∧ dim P ≤ Nat.card J := by
  simpa only [torus_dim] using select_under hz hp (tile_large hp ht)
end Koala73.Geometry.Tile71
end
end

/- PolyPrime71 -/
section
/- The affine chart proof is adapted from the 73-bit Segre modules. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Tile71
open MvPolynomial Finset Filter
open scoped Classical
variable {k : Type*} [Field k]
local notation "R" => MvPolynomial J k
variable {m n : ℕ}
abbrev pushTile : R →ₐ[k] MvPolynomial (Corners) k := rename (tileUnit)
variable {T : Finset (J → k)} {P : Ideal (MvPolynomial (Corners) k)}
  {B : ℚ}
theorem tile_back (x : J → k) (p : R) :
    eval (tilePoint x) (pushTile p) = eval x p := by
  rw [pushTile, eval_rename]
  have he : tilePoint x ∘ tileUnit = x := by ext i; simp
  rw [he]
theorem tile_axis (h : Concentrated B (T.image (tilePoint)) P)
    (hc : 1 < B) (hd : ((8:ℕ) : ℚ) < B) (i : Corners) :
    MvPolynomial.X i - pushTile (monomial i.val (1:k)) ∈ P := by
  refine h.impose (by linarith) (t := 1) (by decide) ?_ ?_
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
    rw [thick_one,aeval_eq_eval,map_sub,eval_X,tile_back]
    exact sub_self _
  · have he : (pushTile (monomial i.val (1:k))).totalDegree ≤ (8:ℕ) :=
      (totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans
        (show i.val.degree ≤ 8 from i.property.1))
    rw [Nat.cast_one,mul_one]
    refine lt_of_le_of_lt (Nat.cast_le.mpr (totalDegree_sub _ _)) ?_
    rw [totalDegree_X,Nat.cast_max,Nat.cast_one]
    exact max_lt hc (lt_of_le_of_lt (Nat.cast_le.mpr he) hd)
theorem tile_mod (h : Concentrated B (T.image (tilePoint)) P)
    (hc : 1 < B) (hd : ((8:ℕ) : ℚ) < B) (Q : MvPolynomial (Corners) k) :
    Q - pushTile (tile Q) ∈ P := by
  let π := Ideal.Quotient.mkₐ k P
  have he : π = π.comp ((pushTile).comp (tile)) := by
    ext i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,tile_X]
    exact Ideal.Quotient.eq.mpr (tile_axis h hc hd i)
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun he Q)
theorem tile_le (h : Concentrated B (T.image (tilePoint)) P)
    (hc : 1 < B) (hd : ((8:ℕ) : ℚ) < B) : torus k ≤ P := by
  intro Q hQ
  have he := tile_mod h hc hd Q
  rwa [RingHom.mem_ker.mp hQ,map_zero,sub_zero] at he
theorem dimension (h : Concentrated B (T.image tilePoint) P) (hd : (8:ℕ) < B)
    (Q : MvPolynomial Corners k) (hc : (Q.totalDegree : ℚ) < B)
    (hn : tile Q ≠ 0) (hv : ∀ x ∈ T, eval x (tile Q) = 0) :
    dim P ≤ 3 := by
  have h₁ : 1 < B := by norm_num at hd;linarith
  have hm : Q ∈ P := by
    refine h.impose (by linarith) (by decide : 0 < 1) ?_ ?_
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
      rw [thick_one,aeval_eq_eval,tile_eval,hv _ hy]
    · rwa [Nat.cast_one,mul_one]
  have hP : (torus k).IsPrime := RingHom.ker_isPrime _
  have hne : Q ∉ torus k := fun hz => hn (RingHom.mem_ker.mp hz)
  have hu := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hP (f := Q) hne le_rfl).1
  have hr : dim P ≤ dim (torus k ⊔ Ideal.span {Q}) :=
    natDegree_affineHilbertPolynomial_le_of_le
      (sup_le (tile_le h h₁ hd) ((Ideal.span_singleton_le_iff_mem _).mpr hm))
  exact (hr.trans hu).trans_eq (by change dim (torus k) - 1 = 3;rw [torus_dim];simp [J])
end Koala73.Geometry.Tile71
end
end

/- TiltSample71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Tilt71
open Geometry Geometry.Tile71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
abbrev At := J → Generic
abbrev Forms := MvPolynomial J Generic
abbrev Series := MvPolynomial J (Polynomial K)
abbrev ProductRing := MvPolynomial Corners Generic
abbrev radix : J → ℕ := fun i => if i=0 then 5 else 4
abbrev wt : J → ℕ := fun i => 300 * radix i
abbrev budget : ℕ := 235900 * 300
abbrev whereJet (g : Decoders) (z : K) : At := atJet (k:=3) g z
theorem pos (i : J) : 0 < wt i := by fin_cases i <;> decide
theorem wchar (i : J) : (wt i : Generic) ≠ 0 :=
  fun hz => Nat.not_dvd_of_pos_of_lt (pos i) (by fin_cases i <;> decide : wt i < 2130706433)
    ((CharP.cast_eq_zero_iff _ 2130706433 _).mp hz)
theorem lift_cost {p : Forms} {e f : ℕ}
    (hd : WeightCap radix e p) (hi : WeightCap Fin.val f p)
    (h₁ : 300*e ≤ 8*n) (h₂ : 1200*f ≤ 6*n) (c : At) :
    ∃ Q : ProductRing, Q.totalDegree ≤ n ∧ tile Q = pull wt c p := by
  apply tile_lift
  · exact (WeightCap.power (a:=fun _ => 1) (t:=wt) ((hd.scale 300).decrease (fun i => wt i * 1) (by simp [wt])) c).mono h₁
  · exact (WeightCap.power (a:=Fin.val) (t:=wt) ((hi.scale 1200).decrease (fun i => wt i * i.val) (by intro i; fin_cases i <;> decide)) c).mono h₂
structure Grid (g : Decoders) (t : Finset K) (b : ℕ) where
  c : At
  T : Finset At
  P : Ideal ProductRing
  dense : Concentrated b (T.image tilePoint) P
  projected : ∀ x ∈ T, ∃ z ∈ t, project wt c x = whereJet g z
def rate (j : ℕ) := if j=4 then 1001 else budget
theorem sample (hg : Pond71 r g t a) (hs : u ⊆ t)
    (hl : 103490000000000000 ≤ u.card) :
    ∃ j, j ≤ 4 ∧ ∃ V : Grid g u (rate j), dim V.P = j := by
  obtain ⟨c,T,hT,hproj⟩ := full_fibres pos wchar (u.image (whereJet g))
  rw [card_image_of_injOn ((LakeRidge71.injective hg.toPacket).mono
    (show (u:Set K) ⊆ (t:Set K) from fun _ hx => hs hx))] at hT
  let p : ℕ → ℚ := fun i => allowance rate i
  have hr (i : ℕ) : 0 < rate i := by unfold rate;split <;> decide
  have hp (i : ℕ) : 0 < p i := by unfold p;exact_mod_cast allowance_pos rate hr i
  have hJ : Nat.card J = 4 := by simp [J]
  have hc : allowance rate 4 * 756 < T.card := by
    rw [hT]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right (∏ i, wt i) hl)
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
    decide +kernel
  obtain ⟨P,hcl,hub⟩ := tile_choose (T:=T) (p:=p) (by simp [p,allowance]) hp
    (by rw [hJ];unfold p;exact_mod_cast hc)
  have hv : Concentrated (rate (dim P)) (T.image tilePoint) P := by
    refine ⟨p,hp,?_,hcl⟩
    change (allowance rate (dim P - 1) : ℚ) * rate (dim P) ≤ allowance rate (dim P)
    suffices hh : allowance rate (dim P - 1) * rate (dim P) = allowance rate (dim P)
      by exact_mod_cast hh.le
    conv => rhs; rw [← Nat.sub_add_cancel hcl.positive,allowance,Nat.sub_add_cancel hcl.positive]
  refine ⟨dim P,hub.trans_eq hJ,⟨c,T,P,hv,?_⟩,rfl⟩
  intro x hx
  obtain ⟨z,hz,he⟩ := mem_image.mp (hproj x hx)
  exact ⟨z,hz,he.symm⟩
theorem grid (hg : Pond71 r g t a) (hs : u ⊆ t)
    (hl : 103490000000000000 ≤ u.card) {f : Series}
    (hn : f ≠ 0) (ht : f.totalDegree ≤ 4) (hi : WeightCap Fin.val 5 f)
    (hv : ∀ z ∈ u, eval (jet g z) f = 0) :
    Nonempty (Grid g u budget) := by
  obtain ⟨j,_,V,hd⟩ := sample hg hs hl
  by_cases he : j = 4
  · subst j
    obtain ⟨Q,hQ,hq⟩ := lift_cost (n:=1000) ((((WeightCap.of_total ht).scale 5).decrease radix (by intro i; fin_cases i <;> decide)).mapped toGeneric)
      (hi.mapped toGeneric) (by decide) (by decide) V.c
    have hh : tile Q ≠ 0 := by
      rw [hq]
      exact (map_ne_zero_iff _ (pull_injective _ pos _)).mpr
        ((map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hn)
    have hdim := Tile71.dimension V.dense (by norm_num [rate]) Q
      (by exact_mod_cast hQ.trans_lt (show 1000 < rate 4 by decide)) hh (by
        intro x hx
        obtain ⟨z,hz,hx⟩ := V.projected x hx
        rw [hq,eval_pull,hx]
        exact (to_curve g z f).trans (by rw [hv z hz,map_zero]))
    omega
  rw [rate,ite_eq_right he] at V
  exact ⟨V⟩
end Koala73.Slices.Orbit.Tilt71
end
end

/- TiltGrid71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Tilt71
open Geometry Geometry.Tile71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
namespace Grid
variable (V : Grid g t budget)
abbrev population := V.T.image (tilePoint)
abbrev sample := sites V.population V.P
def labels : Finset K := t.filter fun z =>
  ∃ x, tilePoint x ∈ V.sample ∧ project wt V.c x = whereJet g z
theorem sub : V.labels ⊆ t := filter_subset _ _
theorem labelled (y : Corners → Generic) (hy : y ∈ V.sample) :
    ∃ z ∈ V.labels, ∃ x, y = tilePoint x ∧ project wt V.c x = whereJet g z := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
  obtain ⟨z,hz,hp⟩ := V.projected x hx
  exact ⟨z,mem_filter.mpr ⟨hz,x,hy,hp⟩,x,rfl,hp⟩
include V in
theorem large : ((8:ℕ) : ℚ) < (budget : ℚ) := by norm_num [budget]
include V in
theorem one_lt : 1 < (budget : ℚ) := by norm_num [budget]
include V in
theorem pay_pos : 0 < (budget : ℚ) := by norm_num [budget]
def floor : Ideal (Forms) := V.P.comap (pushTile)
def locus : Ideal (Forms) := downstairs wt V.c V.floor
variable {p : Forms}
theorem identity (ht : WeightCap radix 5 p) (hi : WeightCap Fin.val 3 p)  (hv : ∀ z ∈ V.labels, eval (whereJet g z) p = 0) : p ∈ V.locus := by
  obtain ⟨Q,hQ,hq⟩ := lift_cost (n:=600) ht hi (by decide) (by decide) V.c
  have hm : Q ∈ V.P := by
    refine V.dense.impose V.pay_pos (by decide : 0 < 1) ?_ ?_
    · intro y hy
      obtain ⟨z,hz,x,rfl,hx⟩ := V.labelled y hy
      rw [thick_one,aeval_eq_eval,tile_eval,hq,eval_pull,hx,hv z hz]
    · rw [Nat.cast_one,mul_one]; exact_mod_cast hQ.trans_lt (show 600 < budget by decide)
  have hm' := tile_mod V.dense V.one_lt V.large Q
  rw [hq] at hm'
  change pushTile (pull wt V.c p) ∈ V.P
  simpa only [sub_sub_cancel] using V.P.sub_mem hm hm'
theorem dim_locus : dim V.locus = dim V.P := by
  rw [locus,down_dim _ pos]
  let g : Forms ⧸ V.floor →ₐ[Generic] ProductRing ⧸ V.P :=
    Ideal.quotientMapₐ V.P (pushTile) le_rfl
  have hg (p : Forms) : g (Ideal.Quotient.mk V.floor p) =
      Ideal.Quotient.mk V.P (pushTile p) := rfl
  apply (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
  · apply RingHom.Finite.of_surjective
    intro a
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨Ideal.Quotient.mk V.floor (tile P),?_⟩
    exact (Ideal.Quotient.eq.mpr (tile_mod V.dense V.one_lt V.large P)).symm
  · intro a b hab
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hg,hg,Ideal.Quotient.eq] at hab
    rw [Ideal.Quotient.eq]
    change pushTile (u-v) ∈ V.P
    rwa [map_sub]
theorem different (y : K) : ∃ z ∈ V.labels, g z ≠ g y := by
  by_contra! hn
  have hv : 0 < dim V.locus := V.dense.positive.trans_eq V.dim_locus.symm
  obtain ⟨i,hi⟩ := Screen.varying hv (whereJet g)
  apply hi y
  apply V.identity
  · exact ((WeightCap.var _).mono (by fin_cases i <;> decide)).sub ((WeightCap.const _).mono (by decide))
  · exact ((WeightCap.var _).mono (Nat.le_of_lt_succ (show i.val < 4 from i.isLt))).sub
      ((WeightCap.const _).mono (by decide))
  intro z hz
  have he : whereJet g z = whereJet g y := by
    funext l; simp [whereJet,atJet,jet,hn z hz]
  rw [map_sub,eval_X,eval_C,he,sub_self]
end Grid
end Koala73.Slices.Orbit.Tilt71
end
end

/- TiltMotion71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Tilt71
open Geometry Geometry.Tile71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
open Motion
def axis : Bool → J → ℕ
  | false => radix
  | true => Fin.val
def pace : Bool → ℕ
  | false => 16
  | true => 3
def rise : Bool → ℕ
  | false => 0
  | true => 1
abbrev top : J := Fin.last 3
structure Equation (p : Series) : Prop where
  degree : p.totalDegree ≤ 4
  index : WeightCap Fin.val 5 p
  bare : pderiv top (pderiv top p) = 0
variable {p : Series}
namespace Equation
variable (h : Equation p)
theorem move (i : Bool) (j : J) :
    WeightCap (axis i) (axis i j+rise i) (stride top j) := by
  rw [stride]
  split
  · refine ((WeightCap.var (w:=axis i) _).scal _).mono ?_
    cases i
    · have hrad (l : J) (hl : 0 < l.val) : radix l = 4 := by
        apply if_neg; intro e; rw [e] at hl; exact (lt_irrefl 0) hl
      have hj : 4 ≤ radix j := by unfold radix;split <;> decide
      simp only [axis,rise,Nat.add_zero]
      rw [hrad _ (Nat.zero_lt_succ j.val)]
      exact hj
    · simp [axis,rise]
  exact WeightCap.zero
theorem shift (i : Bool) {q : Series} (hc : WeightCap (axis i) n q) :
    WeightCap (axis i) (n+rise i) (along (stride top) q) := by
  apply ((hc.via (dotC_support q)).mono (Nat.le_add_right ..)).add
  apply WeightCap.sum
  intro j _
  exact hc.pd_mul j (move i j)
include h in
theorem den (i : Bool) :
    WeightCap (axis i) (pace i - rise i) (pderiv top p) := by
  cases i
  · exact (((WeightCap.of_total h.degree).scale 5).decrease radix (by intro j; fin_cases j <;> decide)).pd top
  · exact h.index.pd top
include h in
theorem num (i : Bool) :
    WeightCap (axis i) (axis i top + pace i - rise i) p := by
  cases i
  · exact ((WeightCap.of_total h.degree).scale 5).decrease radix (by intro j; fin_cases j <;> decide)
  · exact h.index
def field (h : Equation p) (i : Bool) : Motion (axis i) (pace i) K where
  base := pderiv top p
  drift := along (stride top) (pderiv top p)
  vector := Motion.topStep top (stride top) p
  low := (h.den i).mono (Nat.sub_le ..)
  low' := (shift i (h.den i)).mono (by cases i <;> decide)
  steps := by
    intro j
    rw [Motion.topStep]
    split
    next he =>
      subst j
      exact (shift i (h.num i)).neg.mono (by cases i <;> decide)
    · exact ((move i j).mul (h.den i)).mono (by cases i <;> simp [rise,pace])
theorem path (h : Equation p) (he : eval (jet g z) p = 0) :
    (h.field false).Path (jet g z) := by
  let i := top
  let x := jet g z (k:=3)
  let v := stride i
  have hi : v i = 0 := stride_zero i
  have hs : ∀ j, j ≠ i → eval x (v j) = Polynomial.derivative (x j) := by
    have hcurve : curve i g z = x := by
      funext j
      unfold curve
      rw [ite_eq_left (show j.val ≤ i.val from Nat.le_of_lt_succ j.isLt)]
    rw [← hcurve]
    exact stride_eval i g z
  have hz : eval x p = 0 := he
  constructor
  · change eval x (along v (pderiv i p)) = Polynomial.derivative (eval x (pderiv i p))
    let u := fun t => (C (Polynomial.derivative (x t)) : Series)
    have he := along_eval u x (by simp [u]) (pderiv i p)
    rw [←he,along,along,map_add,map_add,map_sum,map_sum]
    apply congrArg (_ + ·)
    refine sum_congr rfl fun j _ => ?_
    by_cases hx : j = i
    · rw [hx,show pderiv i (pderiv i p) = 0 from h.bare,zero_mul,zero_mul]
    rw [map_mul,map_mul,hs j hx]
    simp [u]
  intro j
  change eval x (topStep i v p j) = eval x (pderiv i p) * _
  rw [topStep]
  split
  next hu =>
    subst j
    let u := fun t => (C (Polynomial.derivative (x t)) : Series)
    have he := along_eval u x (by simp [u]) p
    rw [hz,map_zero,along,map_add,map_sum] at he
    rw [map_neg,along,map_add,map_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he ⊢
    have hsum : (∑ j ∈ univ.erase i, eval x (pderiv j p * v j)) =
        ∑ j ∈ univ.erase i, eval x (pderiv j p * u j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [map_mul,map_mul,hs _ (mem_erase.mp hj).1]
      simp [u]
    rw [hi,mul_zero,map_zero,zero_add,hsum]
    rw [map_mul,show eval x (u i) = Polynomial.derivative (x i) by simp [u]] at he
    linear_combination -he
  next hn => rw [map_mul,hs _ hn,mul_comm]
end Equation
end Koala73.Slices.Orbit.Tilt71
end
end

/- TiltRead71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Tilt71
open Geometry Geometry.Tile71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
variable {p : Series}
namespace Equation
variable (h : Equation p)
open Screen LakeScreen71
def reader (j : ℕ) : Forms :=
  C (toGeneric (Polynomial.C (j.factorial : K)⁻¹)) *
    LakeRidge71.gen ((h.field false).follow (MvPolynomial.X 0) j)
theorem free (j : ℕ) (i : Bool) :
    (h.field false).follow (MvPolynomial.X 0) j = (h.field i).follow (MvPolynomial.X 0) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Motion.follow,Motion.follow,ih];rfl
theorem read_cost (j : ℕ) (i : Bool) :
    WeightCap (axis i) (5+j*pace i) (h.reader j) := by
  rw [reader,h.free j i]
  exact (((h.field i).follow_bound (m:=5) ((WeightCap.var _).mono (by cases i <;> decide)) j).mapped _).scal _
theorem read_path (he : eval (jet g z) p = 0) (j : ℕ) (hj : j ≤ 131500) :
    eval (whereJet g z) (h.reader j) =
      eval (whereJet g z) (LakeRidge71.gen (pderiv top p)) ^ j * toGeneric (Polynomial.hasseDeriv j (g z)) := by
  rw [whereJet,reader,map_mul,eval_C,LakeRidge71.to_curve,Motion.follow_apply _ (h.path he),eval_X,jet0,LakeRidge71.to_curve,
    ←hasse_from_iterate (Early.fac7 (hj.trans_lt (by decide))),map_mul,map_pow,map_mul]
  unfold field
  ring
theorem costed (c : At) (l : Slots71) :
    ∃ Q : ProductRing, Q.totalDegree ≤ width71 3000 600 l ∧
      tile Q = pull wt c (pack71 (LakeRidge71.gen (pderiv top p)) h.reader l) := by
  cases l with
  | none =>
    exact lift_cost ((h.den false).mapped _) ((h.den true).mapped _) (by decide) (by decide) c
  | some l =>
    exact lift_cost (h.read_cost l.val false) (h.read_cost l.val true)
      (by simp only [pace,width71];omega) (by simp only [pace,width71];omega) c
theorem bound (h : Equation p) (hg : Pond71 r g t a) (hd : a ≤ 131500) (hs : u ⊆ t)
    (hv : ∀ z ∈ u, eval (jet g z) p = 0)
    (hn : ∀ z ∈ u, eval (jet g z) (pderiv top p) ≠ 0) :
    u.card < 103490000000000000 := by
  by_contra! hl
  have hp : p ≠ 0 := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < u.card by omega)
    intro hx
    apply hn z hz
    rw [hx,map_zero,map_zero]
  obtain ⟨V⟩ := grid hg hs hl hp h.degree h.index hv
  have hc : OnCurve (whereJet g) g V.labels (LakeRidge71.gen (pderiv top p)) h.reader 131500 :=
    fun z hz _ hj => h.read_path (hv z (V.sub hz)) _ hj
  choose F hf he using fun l => h.costed V.c l
  have hx (y : At) (z : K) (hy : project wt V.c y = whereJet g z) (l : Slots71) :
      eval (tilePoint y) (F l) = coords71 (whereJet g) (LakeRidge71.gen (pderiv top p)) h.reader z l := by
    rw [tile_eval,he,eval_pull,hy]
    rfl
  apply by_lift71 hg.toPacket hd hg.full (V.sub.trans hs) hc (s:=300) (by decide)
    (by decide : 3000 ≤ 10*300) (by decide : 600 ≤ 2*300) _ V.dense (by norm_num [budget]) hf
  · intro v hh
    obtain ⟨z,hz,y,rfl,hy⟩ := V.labelled v hh
    exact ⟨z,hz,hx y z hy⟩
  · intro z hz
    obtain ⟨y,hy,hy'⟩ := (mem_filter.mp hz).2
    exact ⟨_,hy,hx y z hy'⟩
  · intro y
    obtain ⟨z,hz,hne⟩ := V.different y
    refine ⟨z,mem_filter.mpr ⟨hz,?_⟩,hne⟩
    rw [whereJet,LakeRidge71.to_curve]
    exact (map_ne_zero_iff _ injGeneric).mpr (hn z (V.sub hz))
end Equation
end Koala73.Slices.Orbit.Tilt71
end
end

/- TiltQuartic71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Tilt71
open Geometry Geometry.Tile71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
variable {f : LakeCove71.Quad}
theorem quartic (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hs : u ⊆ t) (hl : 103690000000000000 ≤ u.card)
    (ht : f.totalDegree ≤ 4) (hw : WeightCap Fin.val 5 f)
    (hv : ∀ z ∈ u, eval (jet g z) f = 0) : f = 0 := by
  by_cases hj : (3 : Fin 4) ∈ f.vars
  · have hn : pderiv 3 f ≠ 0 := fun he => LakeCove71.absent (ht.trans_lt (by decide)) he hj
    have hw' : WeightCap Fin.val 2 (pderiv 3 f) := hw.pd _
    have ht' : (pderiv 3 f).totalDegree ≤ 3 := LakeCove71.total ((WeightCap.of_total ht).pd 3)
    have hb : pderiv 3 (pderiv 3 f) = 0 :=
      pderiv_eq_zero_of_notMem_vars (LakeCove71.low_index (ht'.trans_lt (by decide)) hw' (by decide))
    let U := u.filter fun z => eval (jet g z) (pderiv 3 f) = 0
    have hsmall : U.card ≤ 200000000000000 := by
      by_contra! hu
      apply hn
      exact Edge71.narrow hg hd ((filter_subset _ _).trans hs) hu (ht'.trans (by decide))
        hw' (fun _ hz => (mem_filter.mp hz).2)
    have hbig : 103490000000000000 ≤ (u \ U).card := by
      rw [card_sdiff_of_subset (show U ⊆ u from filter_subset _ _)]; omega
    have law : Equation f := ⟨ht,hw,hb⟩
    exact (hbig.not_gt (law.bound hg hd (sdiff_subset.trans hs)
      (fun z hz => hv z (mem_sdiff.mp hz).1) (fun z hz he =>
        (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,he⟩)))).elim
  have he : LakeCove71.shrink f = 0 := by
    apply sparseOn hg hs hd (LakeCove71.roomRest (by omega : 1000000000000000 ≤ u.card))
      (by decide) (weight_limit_at (LakeCove71.shrink_degree ht)
        (LakeCove71.shrink_weight hw) (by decide))
    intro z hz
    exact (LakeCove71.shrink_eval hj g z).trans (hv z hz)
  rw [← LakeCove71.unshrink hj,he,map_zero]
end Koala73.Slices.Orbit.Tilt71
end
end

/- PolySample71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Slate71
open Geometry Geometry.Tile71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
abbrev At := J → Generic
abbrev Forms := MvPolynomial J Generic
abbrev Series := MvPolynomial J (Polynomial K)
abbrev ProductRing := MvPolynomial Corners Generic
abbrev wt : J → ℕ := fun _ => 1200
abbrev budget : ℕ := 235900 * 300
abbrev whereJet (g : Decoders) (z : K) : At := atJet (k:=3) g z
theorem pos (i : J) : 0 < wt i := by change 0 < 1200; decide
theorem wchar (i : J) : (wt i : Generic) ≠ 0 :=
  fun hz => Nat.not_dvd_of_pos_of_lt (pos i) (by decide : 1200 < 2130706433)
    ((CharP.cast_eq_zero_iff _ 2130706433 _).mp hz)
theorem lift_cost {p : Forms} {e f : ℕ}
    (hd : WeightCap (fun _ => 1) e p) (hi : WeightCap Fin.val f p)
    (h₁ : 1200*e ≤ 8*n) (h₂ : 1200*f ≤ 6*n) (c : At) :
    ∃ Q : ProductRing, Q.totalDegree ≤ n ∧ tile Q = pull wt c p := by
  apply tile_lift
  · exact (WeightCap.power (a:=fun _ => 1) (t:=wt) (hd.scale 1200) c).mono h₁
  · exact (WeightCap.power (a:=Fin.val) (t:=wt) (hi.scale 1200) c).mono h₂
structure Grid (g : Decoders) (t : Finset K) (b : ℕ) where
  c : At
  T : Finset At
  P : Ideal ProductRing
  dense : Concentrated b (T.image tilePoint) P
  projected : ∀ x ∈ T, ∃ z ∈ t, project wt c x = whereJet g z
def rate (j : ℕ) := if j=4 then 1001 else budget
theorem sample (hg : Pond71 r g t a) (hs : u ⊆ t)
    (hl : 129360000000000000 ≤ u.card) :
    ∃ j, j ≤ 4 ∧ ∃ V : Grid g u (rate j), dim V.P = j := by
  obtain ⟨c,T,hT,hproj⟩ := full_fibres pos wchar (u.image (whereJet g))
  rw [card_image_of_injOn ((LakeRidge71.injective hg.toPacket).mono
    (show (u:Set K) ⊆ (t:Set K) from fun _ hx => hs hx))] at hT
  let p : ℕ → ℚ := fun i => allowance rate i
  have hr (i : ℕ) : 0 < rate i := by unfold rate;split <;> decide
  have hp (i : ℕ) : 0 < p i := by unfold p;exact_mod_cast allowance_pos rate hr i
  have hJ : Nat.card J = 4 := by simp [J]
  have hc : allowance rate 4 * 756 < T.card := by
    rw [hT]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right (∏ i, wt i) hl)
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
    decide +kernel
  obtain ⟨P,hcl,hub⟩ := tile_choose (T:=T) (p:=p) (by simp [p,allowance]) hp
    (by rw [hJ];unfold p;exact_mod_cast hc)
  have hv : Concentrated (rate (dim P)) (T.image tilePoint) P := by
    refine ⟨p,hp,?_,hcl⟩
    change (allowance rate (dim P - 1) : ℚ) * rate (dim P) ≤ allowance rate (dim P)
    suffices hh : allowance rate (dim P - 1) * rate (dim P) = allowance rate (dim P)
      by exact_mod_cast hh.le
    conv => rhs; rw [← Nat.sub_add_cancel hcl.positive,allowance,Nat.sub_add_cancel hcl.positive]
  refine ⟨dim P,hub.trans_eq hJ,⟨c,T,P,hv,?_⟩,rfl⟩
  intro x hx
  obtain ⟨z,hz,he⟩ := mem_image.mp (hproj x hx)
  exact ⟨z,hz,he.symm⟩
theorem grid (hg : Pond71 r g t a) (hs : u ⊆ t)
    (hl : 129360000000000000 ≤ u.card) {f : Series}
    (hn : f ≠ 0) (ht : f.totalDegree ≤ 5) (hi : WeightCap Fin.val 5 f)
    (hv : ∀ z ∈ u, eval (jet g z) f = 0) :
    Nonempty (Grid g u budget) := by
  obtain ⟨j,_,V,hd⟩ := sample hg hs hl
  by_cases he : j = 4
  · subst j
    obtain ⟨Q,hQ,hq⟩ := lift_cost (n:=1000) ((WeightCap.of_total ht).mapped toGeneric)
      (hi.mapped toGeneric) (by decide) (by decide) V.c
    have hh : tile Q ≠ 0 := by
      rw [hq]
      exact (map_ne_zero_iff _ (pull_injective _ pos _)).mpr
        ((map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hn)
    have hdim := Tile71.dimension V.dense (by norm_num [rate]) Q
      (by exact_mod_cast hQ.trans_lt (show 1000 < rate 4 by decide)) hh (by
        intro x hx
        obtain ⟨z,hz,hx⟩ := V.projected x hx
        rw [hq,eval_pull,hx]
        exact (to_curve g z f).trans (by rw [hv z hz,map_zero]))
    omega
  rw [rate,ite_eq_right he] at V
  exact ⟨V⟩
end Koala73.Slices.Orbit.Slate71
end
end

/- PolyGrid71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Slate71
open Geometry Geometry.Tile71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
namespace Grid
variable (V : Grid g t budget)
abbrev population := V.T.image (tilePoint)
abbrev sample := sites V.population V.P
def labels : Finset K := t.filter fun z =>
  ∃ x, tilePoint x ∈ V.sample ∧ project wt V.c x = whereJet g z
theorem sub : V.labels ⊆ t := filter_subset _ _
theorem labelled (y : Corners → Generic) (hy : y ∈ V.sample) :
    ∃ z ∈ V.labels, ∃ x, y = tilePoint x ∧ project wt V.c x = whereJet g z := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
  obtain ⟨z,hz,hp⟩ := V.projected x hx
  exact ⟨z,mem_filter.mpr ⟨hz,x,hy,hp⟩,x,rfl,hp⟩
include V in
theorem large : ((8:ℕ) : ℚ) < (budget : ℚ) := by norm_num [budget]
include V in
theorem one_lt : 1 < (budget : ℚ) := by norm_num [budget]
include V in
theorem pay_pos : 0 < (budget : ℚ) := by norm_num [budget]
def floor : Ideal (Forms) := V.P.comap (pushTile)
def locus : Ideal (Forms) := downstairs wt V.c V.floor
variable {p : Forms}
theorem identity (ht : WeightCap (fun _ => 1) 1 p) (hi : WeightCap Fin.val 3 p)  (hv : ∀ z ∈ V.labels, eval (whereJet g z) p = 0) : p ∈ V.locus := by
  obtain ⟨Q,hQ,hq⟩ := lift_cost (n:=600) ht hi (by decide) (by decide) V.c
  have hm : Q ∈ V.P := by
    refine V.dense.impose V.pay_pos (by decide : 0 < 1) ?_ ?_
    · intro y hy
      obtain ⟨z,hz,x,rfl,hx⟩ := V.labelled y hy
      rw [thick_one,aeval_eq_eval,tile_eval,hq,eval_pull,hx,hv z hz]
    · rw [Nat.cast_one,mul_one]; exact_mod_cast hQ.trans_lt (show 600 < budget by decide)
  have hm' := tile_mod V.dense V.one_lt V.large Q
  rw [hq] at hm'
  change pushTile (pull wt V.c p) ∈ V.P
  simpa only [sub_sub_cancel] using V.P.sub_mem hm hm'
theorem dim_locus : dim V.locus = dim V.P := by
  rw [locus,down_dim _ pos]
  let g : Forms ⧸ V.floor →ₐ[Generic] ProductRing ⧸ V.P :=
    Ideal.quotientMapₐ V.P (pushTile) le_rfl
  have hg (p : Forms) : g (Ideal.Quotient.mk V.floor p) =
      Ideal.Quotient.mk V.P (pushTile p) := rfl
  apply (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
  · apply RingHom.Finite.of_surjective
    intro a
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨Ideal.Quotient.mk V.floor (tile P),?_⟩
    exact (Ideal.Quotient.eq.mpr (tile_mod V.dense V.one_lt V.large P)).symm
  · intro a b hab
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hg,hg,Ideal.Quotient.eq] at hab
    rw [Ideal.Quotient.eq]
    change pushTile (u-v) ∈ V.P
    rwa [map_sub]
theorem different (y : K) : ∃ z ∈ V.labels, g z ≠ g y := by
  by_contra! hn
  have hv : 0 < dim V.locus := V.dense.positive.trans_eq V.dim_locus.symm
  obtain ⟨i,hi⟩ := Screen.varying hv (whereJet g)
  apply hi y
  apply V.identity
  · exact ((WeightCap.var _).mono le_rfl).sub ((WeightCap.const _).mono (by decide))
  · exact ((WeightCap.var _).mono (Nat.le_of_lt_succ (show i.val < 4 from i.isLt))).sub
      ((WeightCap.const _).mono (by decide))
  intro z hz
  have he : whereJet g z = whereJet g y := by
    funext l; simp [whereJet,atJet,jet,hn z hz]
  rw [map_sub,eval_X,eval_C,he,sub_self]
end Grid
end Koala73.Slices.Orbit.Slate71
end
end

/- PolyMotion71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Slate71
open Geometry Geometry.Tile71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
open Motion
def axis : Bool → J → ℕ
  | false => fun _ => 1
  | true => Fin.val
def pace : Bool → ℕ
  | false => 4
  | true => 3
def rise : Bool → ℕ
  | false => 0
  | true => 1
abbrev top : J := Fin.last 3
structure Equation (p : Series) : Prop where
  degree : p.totalDegree ≤ 5
  index : WeightCap Fin.val 5 p
  bare : pderiv top (pderiv top p) = 0
variable {p : Series}
namespace Equation
variable (h : Equation p)
theorem move (i : Bool) (j : J) :
    WeightCap (axis i) (axis i j+rise i) (stride top j) := by
  rw [stride]
  split
  · refine ((WeightCap.var (w:=axis i) _).scal _).mono ?_
    cases i <;> simp [axis,rise]
  exact WeightCap.zero
theorem shift (i : Bool) {q : Series} (hc : WeightCap (axis i) n q) :
    WeightCap (axis i) (n+rise i) (along (stride top) q) := by
  apply ((hc.via (dotC_support q)).mono (Nat.le_add_right ..)).add
  apply WeightCap.sum
  intro j _
  exact hc.pd_mul j (move i j)
include h in
theorem den (i : Bool) :
    WeightCap (axis i) (pace i - rise i) (pderiv top p) := by
  cases i
  · exact (WeightCap.of_total h.degree).pd top
  · exact h.index.pd top
include h in
theorem num (i : Bool) :
    WeightCap (axis i) 5 p := by
  cases i
  · exact WeightCap.of_total h.degree
  · exact h.index
def field (h : Equation p) (i : Bool) : Motion (axis i) (pace i) K where
  base := pderiv top p
  drift := along (stride top) (pderiv top p)
  vector := Motion.topStep top (stride top) p
  low := (h.den i).mono (Nat.sub_le ..)
  low' := (shift i (h.den i)).mono (by cases i <;> decide)
  steps := by
    intro j
    rw [Motion.topStep]
    split
    next he =>
      subst j
      exact (shift i (h.num i)).neg.mono (by cases i <;> decide)
    · exact ((move i j).mul (h.den i)).mono (by cases i <;> simp [rise,pace])
theorem path (h : Equation p) (he : eval (jet g z) p = 0) :
    (h.field false).Path (jet g z) := by
  let i := top
  let x := jet g z (k:=3)
  let v := stride i
  have hi : v i = 0 := stride_zero i
  have hs : ∀ j, j ≠ i → eval x (v j) = Polynomial.derivative (x j) := by
    have hcurve : curve i g z = x := by
      funext j
      unfold curve
      rw [ite_eq_left (show j.val ≤ i.val from Nat.le_of_lt_succ j.isLt)]
    rw [← hcurve]
    exact stride_eval i g z
  have hz : eval x p = 0 := he
  constructor
  · change eval x (along v (pderiv i p)) = Polynomial.derivative (eval x (pderiv i p))
    let u := fun t => (C (Polynomial.derivative (x t)) : Series)
    have he := along_eval u x (by simp [u]) (pderiv i p)
    rw [←he,along,along,map_add,map_add,map_sum,map_sum]
    apply congrArg (_ + ·)
    refine sum_congr rfl fun j _ => ?_
    by_cases hx : j = i
    · rw [hx,show pderiv i (pderiv i p) = 0 from h.bare,zero_mul,zero_mul]
    rw [map_mul,map_mul,hs j hx]
    simp [u]
  intro j
  change eval x (topStep i v p j) = eval x (pderiv i p) * _
  rw [topStep]
  split
  next hu =>
    subst j
    let u := fun t => (C (Polynomial.derivative (x t)) : Series)
    have he := along_eval u x (by simp [u]) p
    rw [hz,map_zero,along,map_add,map_sum] at he
    rw [map_neg,along,map_add,map_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he ⊢
    have hsum : (∑ j ∈ univ.erase i, eval x (pderiv j p * v j)) =
        ∑ j ∈ univ.erase i, eval x (pderiv j p * u j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [map_mul,map_mul,hs _ (mem_erase.mp hj).1]
      simp [u]
    rw [hi,mul_zero,map_zero,zero_add,hsum]
    rw [map_mul,show eval x (u i) = Polynomial.derivative (x i) by simp [u]] at he
    linear_combination -he
  next hn => rw [map_mul,hs _ hn,mul_comm]
end Equation
end Koala73.Slices.Orbit.Slate71
end
end

/- PolyRead71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Slate71
open Geometry Geometry.Tile71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
variable {p : Series}
namespace Equation
variable (h : Equation p)
open Screen LakeScreen71
def reader (j : ℕ) : Forms :=
  C (toGeneric (Polynomial.C (j.factorial : K)⁻¹)) *
    LakeRidge71.gen ((h.field false).follow (MvPolynomial.X 0) j)
theorem free (j : ℕ) (i : Bool) :
    (h.field false).follow (MvPolynomial.X 0) j = (h.field i).follow (MvPolynomial.X 0) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Motion.follow,Motion.follow,ih];rfl
theorem read_cost (j : ℕ) (i : Bool) :
    WeightCap (axis i) (1+j*pace i) (h.reader j) := by
  rw [reader,h.free j i]
  exact (((h.field i).follow_bound (m:=1) ((WeightCap.var _).mono (by cases i <;> decide)) j).mapped _).scal _
theorem read_path (he : eval (jet g z) p = 0) (j : ℕ) (hj : j ≤ 131500) :
    eval (whereJet g z) (h.reader j) =
      eval (whereJet g z) (LakeRidge71.gen (pderiv top p)) ^ j * toGeneric (Polynomial.hasseDeriv j (g z)) := by
  rw [whereJet,reader,map_mul,eval_C,LakeRidge71.to_curve,Motion.follow_apply _ (h.path he),eval_X,jet0,LakeRidge71.to_curve,
    ←hasse_from_iterate (Early.fac7 (hj.trans_lt (by decide))),map_mul,map_pow,map_mul]
  unfold field
  ring
theorem costed (c : At) (l : Slots71) :
    ∃ Q : ProductRing, Q.totalDegree ≤ width71 3000 600 l ∧
      tile Q = pull wt c (pack71 (LakeRidge71.gen (pderiv top p)) h.reader l) := by
  cases l with
  | none =>
    exact lift_cost ((h.den false).mapped _) ((h.den true).mapped _) (by decide) (by decide) c
  | some l =>
    exact lift_cost (h.read_cost l.val false) (h.read_cost l.val true)
      (by simp only [pace,width71];omega) (by simp only [pace,width71];omega) c
theorem bound (h : Equation p) (hg : Pond71 r g t a) (hd : a ≤ 131500) (hs : u ⊆ t)
    (hv : ∀ z ∈ u, eval (jet g z) p = 0)
    (hn : ∀ z ∈ u, eval (jet g z) (pderiv top p) ≠ 0) :
    u.card < 129360000000000000 := by
  by_contra! hl
  have hp : p ≠ 0 := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < u.card by omega)
    intro hx
    apply hn z hz
    rw [hx,map_zero,map_zero]
  obtain ⟨V⟩ := grid hg hs hl hp h.degree h.index hv
  have hc : OnCurve (whereJet g) g V.labels (LakeRidge71.gen (pderiv top p)) h.reader 131500 :=
    fun z hz _ hj => h.read_path (hv z (V.sub hz)) _ hj
  choose F hf he using fun l => h.costed V.c l
  have hx (y : At) (z : K) (hy : project wt V.c y = whereJet g z) (l : Slots71) :
      eval (tilePoint y) (F l) = coords71 (whereJet g) (LakeRidge71.gen (pderiv top p)) h.reader z l := by
    rw [tile_eval,he,eval_pull,hy]
    rfl
  apply by_lift71 hg.toPacket hd hg.full (V.sub.trans hs) hc (s:=300) (by decide)
    (by decide : 3000 ≤ 10*300) (by decide : 600 ≤ 2*300) _ V.dense (by norm_num [budget]) hf
  · intro v hh
    obtain ⟨z,hz,y,rfl,hy⟩ := V.labelled v hh
    exact ⟨z,hz,hx y z hy⟩
  · intro z hz
    obtain ⟨y,hy,hy'⟩ := (mem_filter.mp hz).2
    exact ⟨_,hy,hx y z hy'⟩
  · intro y
    obtain ⟨z,hz,hne⟩ := V.different y
    refine ⟨z,mem_filter.mpr ⟨hz,?_⟩,hne⟩
    rw [whereJet,LakeRidge71.to_curve]
    exact (map_ne_zero_iff _ injGeneric).mpr (hn z (V.sub hz))
end Equation
end Koala73.Slices.Orbit.Slate71
end
end

/- PolyQuintic71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Slate71
open Geometry Geometry.Tile71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
variable {f : LakeCove71.Quad}
theorem quintic (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hs : u ⊆ t) (hl : 129560000000000000 ≤ u.card)
    (ht : f.totalDegree ≤ 5) (hw : WeightCap Fin.val 5 f)
    (hv : ∀ z ∈ u, eval (jet g z) f = 0) : f = 0 := by
  by_cases hj : (3 : Fin 4) ∈ f.vars
  · have hn : pderiv 3 f ≠ 0 := fun he => LakeCove71.absent (ht.trans_lt (by decide)) he hj
    have hw' : WeightCap Fin.val 2 (pderiv 3 f) := hw.pd _
    have ht' : (pderiv 3 f).totalDegree ≤ 4 := LakeCove71.total ((WeightCap.of_total ht).pd 3)
    have hb : pderiv 3 (pderiv 3 f) = 0 :=
      pderiv_eq_zero_of_notMem_vars (LakeCove71.low_index (ht'.trans_lt (by decide)) hw' (by decide))
    let U := u.filter fun z => eval (jet g z) (pderiv 3 f) = 0
    have hsmall : U.card ≤ 200000000000000 := by
      by_contra! hu
      apply hn
      exact Edge71.narrow hg hd ((filter_subset _ _).trans hs) hu (ht'.trans (by decide))
        hw' (fun _ hz => (mem_filter.mp hz).2)
    have hbig : 129360000000000000 ≤ (u \ U).card := by
      rw [card_sdiff_of_subset (show U ⊆ u from filter_subset _ _)]; omega
    have law : Equation f := ⟨ht,hw,hb⟩
    exact (hbig.not_gt (law.bound hg hd (sdiff_subset.trans hs)
      (fun z hz => hv z (mem_sdiff.mp hz).1) (fun z hz he =>
        (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,he⟩)))).elim
  have he : LakeCove71.shrink f = 0 := by
    apply sparseOn hg hs hd (LakeCove71.roomRest (by omega : 1000000000000000 ≤ u.card))
      (by decide) (weight_limit_at (LakeCove71.shrink_degree ht)
        (LakeCove71.shrink_weight hw) (by decide))
    intro z hz
    exact (LakeCove71.shrink_eval hj g z).trans (hv z hz)
  rw [← LakeCove71.unshrink hj,he,map_zero]
end Koala73.Slices.Orbit.Slate71
end
end

/- CrownPrice71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCove71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
open Sail (J Space Series Forms At Seg ProductRing group gen atJet jet jet0 to_curve)
variable {u : Finset K}
variable {f : Quad}
def crownB : Frame :=
  ⟨![2,9,18],9,by decide,by intro i;fin_cases i <;> decide,
    by intro i;fin_cases i <;> decide,by decide,
    by rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel⟩
theorem crownB_price : Price crownB 9 4 := by
  constructor
  all_goals try (intro i;fin_cases i)
  all_goals norm_num [Frame.cost,colour,group,crownB,Fin.ext_iff,J]
theorem crownB_limit (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hsu : u ⊆ t) (hl : 88772000000000001 ≤ u.card)
    (ht : f.totalDegree ≤ 9) (hw : WeightCap Fin.val 4 f)
    (hv : ∀ z ∈ u, eval (LakeRidge71.jet g z) f = 0) : f = 0 :=
  blockedRest (N:=88700000000000001) (by decide) (by decide) (by decide)
    (by rw [allowsRest,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel)
    crownB_price hg hd hsu hl ht hw hv
end Koala73.Slices.Orbit.LakeCove71
end
end

/- FirthPrice71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCove71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
open Sail (J Space Series Forms At Seg ProductRing group gen atJet jet jet0 to_curve)
variable {u : Finset K}
variable {f : Quad}
def firthA : Frame :=
  ⟨![2,8,16],4,by decide,by intro i;fin_cases i <;> decide,
    by intro i;fin_cases i <;> decide,by decide,
    by rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel⟩
theorem firthA_price : Price firthA 4 3 := by
  constructor
  all_goals try (intro i;fin_cases i)
  all_goals norm_num [Frame.cost,colour,group,firthA,Fin.ext_iff,J]
theorem firthA_limit (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hsu : u ⊆ t) (hl : 9972000000000001 ≤ u.card)
    (ht : f.totalDegree ≤ 4) (hw : WeightCap Fin.val 3 f)
    (hv : ∀ z ∈ u, eval (LakeRidge71.jet g z) f = 0) : f = 0 :=
  blockedRest (N:=9900000000000001) (by decide) (by decide) (by decide)
    (by rw [allowsRest,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel)
    firthA_price hg hd hsu hl ht hw hv
def firthL : Frame :=
  ⟨![2,16,32],8,by decide,by intro i;fin_cases i <;> decide,
    by intro i;fin_cases i <;> decide,by decide,
    by rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel⟩
theorem firthL_price : Price firthL 8 3 := by
  constructor
  all_goals try (intro i;fin_cases i)
  all_goals norm_num [Frame.cost,colour,group,firthL,Fin.ext_iff,J]
theorem firthL_limit (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hsu : u ⊆ t) (hl : 19872000000000001 ≤ u.card)
    (ht : f.totalDegree ≤ 8) (hw : WeightCap Fin.val 3 f)
    (hv : ∀ z ∈ u, eval (LakeRidge71.jet g z) f = 0) : f = 0 :=
  blockedRest (N:=19800000000000001) (by decide) (by decide) (by decide)
    (by rw [allowsRest,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel)
    firthL_price hg hd hsu hl ht hw hv
def firthB : Frame :=
  ⟨![2,6,12],6,by decide,by intro i;fin_cases i <;> decide,
    by intro i;fin_cases i <;> decide,by decide,
    by rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel⟩
theorem firthB_price : Price firthB 6 4 := by
  constructor
  all_goals try (intro i;fin_cases i)
  all_goals norm_num [Frame.cost,colour,group,firthB,Fin.ext_iff,J]
theorem firthB_limit (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hsu : u ⊆ t) (hl : 59272000000000001 ≤ u.card)
    (ht : f.totalDegree ≤ 6) (hw : WeightCap Fin.val 4 f)
    (hv : ∀ z ∈ u, eval (LakeRidge71.jet g z) f = 0) : f = 0 :=
  blockedRest (N:=59200000000000001) (by decide) (by decide) (by decide)
    (by rw [allowsRest,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel)
    firthB_price hg hd hsu hl ht hw hv
def firthM : Frame :=
  ⟨![2,12,24],12,by decide,by intro i;fin_cases i <;> decide,
    by intro i;fin_cases i <;> decide,by decide,
    by rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel⟩
theorem firthM_price : Price firthM 12 4 := by
  constructor
  all_goals try (intro i;fin_cases i)
  all_goals norm_num [Frame.cost,colour,group,firthM,Fin.ext_iff,J]
theorem firthM_limit (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hsu : u ⊆ t) (hl : 118272000000000001 ≤ u.card)
    (ht : f.totalDegree ≤ 12) (hw : WeightCap Fin.val 4 f)
    (hv : ∀ z ∈ u, eval (LakeRidge71.jet g z) f = 0) : f = 0 :=
  blockedRest (N:=118200000000000001) (by decide) (by decide) (by decide)
    (by rw [allowsRest,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel)
    firthM_price hg hd hsu hl ht hw hv
end Koala73.Slices.Orbit.LakeCove71
end
end

/- DuneBudget71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Dune
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration Slab71 Module
open Slices Slices.Orbit Filtration.Third71 Pivot71.Tail
open scoped Polynomial Classical
variable {S T : Points} {t w q j k z y M R : ℕ} {h v : Forms}
variable {r : I → K}
def Fits (r : I → K) (S : Points) :=
  realized pins (fun i => pin (r i)) (toGeneric Polynomial.X) 131247 178469 S
attribute [local irreducible] srcCost low rows
theorem charge (hr : Fits r S) (hc : Cut S T t w q h)
    (hh : Block k T v) (hz : z ≤ weightedTotalDegree Fin.val v) (hy : y ≤ v.totalDegree)
    (hm : M≤1800) (hl : rows t w q k z y M ≤ 904650770239691)
    (he : ∀ p : Forms, cap 3300 7649 p → (∀ x ∈ S, p ∈ thick x (M+1)) → p = 0) :
    False := by
  let f : ℕ → ℕ := fun i => if i < M then cost t w q k z y i else 0
  have eq : ∑ i ∈ range M, f i = rows t w q k z y M := by
    rw [rows_eq]
    exact sum_congr rfl (fun i hi => ite_eq_left (mem_range.mp hi))
  unfold Fits at hr
  have hb : srcCost 3 3300 7649 1018701052 131247 ≤
      262144 * 9696529893469012 + 47222 * rows t w q k z y M := by
    apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ Tuned.reduced) _)
    have hn : Fintype.card I = 262144 := IRSProfile.card_index
    rw [←hn,←eq]
    have cut := Pivot71.Tail.budget (x:=pins) (a:=toGeneric Polynomial.X) (m:=5708) (W:=3300) (B:=7649) (D:=131247) (E:=1018701052) (M:=M) (g:=47222) (y:=fun i => pin (r i)) pins_away f
    refine cut ?_ ?_
    case refine_2 => left; exact ite_eq_right (lt_irrefl M)
    intro i hi L hL
    have hp (p : Forms) := projected (x:=pins) (a:=toGeneric Polynomial.X) (p:=p) (W:=3300) (B:=7649) (m:=5708) (L:=L) (g:=47222) (t:=i) pins_away hr (by decide : 178469≤131247+47222)
      (by omega : L+1+47222*i≤5708*178469)
    by_cases h : i < M
    · rw [show f i = cost t w q k z y i from ite_eq_left h]
      exact hc.rank (by omega) hh hz hy (fun _ hu => hp _ hu)
    have hbot : (layer pins (fun i => pin (r i)) 3 5708 3300 7649 131247 (L+1)).map
        (face 3 (toGeneric Polynomial.X)).toLinearMap=⊥ := by
      apply eq_bot_iff.mpr
      intro p hp'
      have ht := hp _ hp'
      have heq := he p ht.1 (by rw [show M=i by omega]; exact ht.2)
      rw [heq];exact Submodule.zero_mem _
    rw [hbot,finrank_bot]
    exact Nat.zero_le _
  have hs := Tuned.source 131247 (by decide)
  omega
theorem deepCut (hc : Cut S T t w q h) (hr : Fits r S) (hm : M≤1800)
    (hl : rows t w q 0 0 0 M = R) (hx : R ≤ 904650770239691) :
    ∃ p : Forms, p≠0 ∧ cap (3300-(M+1-t)*w) (7649-(M+1-t)*q) p ∧
      ∀ x ∈ T, p ∈ thick x (M+1) := by
  by_contra! no
  refine charge hr hc (trivial_block T) (Nat.zero_le _) (Nat.zero_le _)
    hm (hl.trans_le hx) ?_
  intro p hp hv
  by_contra hn
  obtain ⟨f,hf,_,hb,hv'⟩ := hc.divide (by omega : M < 2130706433) hn hp hv
  obtain ⟨i,hi,hno⟩ := no f hf hb
  exact hno (hv' i hi)
theorem banCut (hr : Fits r S) (hc : Cut S T t w q h) (hh : Block k T v)
    (hm : M≤1800) (hst : 3300 < width t w k z M ∨ 7649 < width t q k y M)
    (hl : rows t w q k z y M = R) (hx : R ≤ 904650770239691)
    (hz : z ≤ weightedTotalDegree Fin.val v) (hy : y ≤ v.totalDegree) : False := by
  apply charge hr hc hh hz hy hm (hl.trans_le hx)
  intro p hp hv
  by_contra hn
  have hd := hc.both (by omega : M < 2130706433) hh hp hv
  obtain ⟨a,rfl⟩ := hd
  have hw := weight (t:=t) (k:=k) (j:=M) hc.block.1 hh.1 hc.wt hz
  have hq := weight (t:=t) (k:=k) (j:=M) hc.block.1 hh.1
    (hc.degree.trans (degree_le (Loom.highest _ _))) (hy.trans (degree_le (Loom.highest _ _)))
  have ha := right_ne_zero_of_mul hn
  have hb := left_ne_zero_of_mul hn
  obtain ⟨ht,hb'⟩ := hp
  rw [←Loom.cap_equiv,Loom.weight_mul _ hb ha] at ht hb'
  omega
end Koala73.Rest71.Dune
end
end

/- DuneJet71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 54000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Pivot71.Tail.Canvas
open Finset Filtration
attribute [local irreducible] srcCost low volume
theorem volume131247 : volume 39 100 36 99 13206706 131247 = 972026320951 := by
  rw [volume_fast (by decide) (by decide)]
  decide +kernel
theorem surplus131247 : Surplus 39 100 36 99 74 131247 4233271 := by
  refine surplus 39 100 36 99 74 131247 4233271 12 2128 2196222 1008 972026320951
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) ?_ volume131247 (by decide)
  simp only [Tail.shape,card_sigma,four_cost]
  decide +kernel
end Koala73.Pivot71.Tail.Canvas
end
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Canvas71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71 Pivot71.Tail.Canvas
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a D W B w b m n : ℕ}
theorem jet131247 (hg : Packet r g t a) (hd : a ≤ 131247)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) : Jet g t 294 :=
  jet (W:=39) (B:=100) (w:=36) (b:=99) (m:=74) hg hd hm (by decide) (by decide) (by decide) (by decide)
    (surplus131247.room (by decide))
end Koala73.Slices.Orbit.Canvas71
end
end

/- DuneBlock71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Dune71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open LakeCount71
open Filtration.Third71
open Power71 (missed Maximal)
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k w q N : ℕ}
variable {f h q₀ : Forms}
variable {l B H b e : ℕ} {U₀ : Finset K}
theorem block (hr : Rest71.Dune.Fits r (pts g t)) (hs : u ⊆ t) (k : ℕ) (hk : k≤146) :
    ∃ h, Slab71.Block k (pts g u) h ∧ Maximal g u k h := by
  obtain ⟨p,hp,hc,hv⟩ := Pivot71.Tail.Tuned.tight_high (k:=146) pins_away hr IRSProfile.card_index (by decide) (by unfold Pivot71.Tail.Tuned.Room; decide)
  apply Slab71.maximal (show k≤155 by omega) hp ⟨hc.1.mono (by decide),hc.2⟩
  rintro _ ⟨z,hz,rfl⟩
  exact thick_anti _ (by omega : k+1 ≤ 147) (hv _ ⟨z,hs hz,rfl⟩)
end Koala73.Slices.Orbit.Dune71
end
end

/- DunePrice71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCove71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
open Sail (J Space Series Forms At Seg ProductRing group gen atJet jet jet0 to_curve)
variable {u : Finset K}
variable {f : Quad}
def duneN : Frame :=
  ⟨![2,32,64],16,by decide,by intro i;fin_cases i <;> decide,
    by intro i;fin_cases i <;> decide,by decide,
    by rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel⟩
theorem duneN_price : Price duneN 16 3 := by
  constructor
  all_goals try (intro i;fin_cases i)
  all_goals norm_num [Frame.cost,colour,group,duneN,Fin.ext_iff,J]
theorem duneN_limit (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hsu : u ⊆ t) (hl : 41072000000000001 ≤ u.card)
    (ht : f.totalDegree ≤ 16) (hw : WeightCap Fin.val 3 f)
    (hv : ∀ z ∈ u, eval (LakeRidge71.jet g z) f = 0) : f = 0 :=
  blockedRest (N:=41000000000000001) (by decide) (by decide) (by decide)
    (by rw [allowsRest,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel)
    duneN_price hg hd hsu hl ht hw hv
end Koala73.Slices.Orbit.LakeCove71
end
end
