import ProximityPrize.SubmissionLower.BookSpringForeign7059

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7059.Spring
noncomputable section
open Finset Module IntermediateField
open scoped Pointwise Classical IntermediateField

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {V : Submodule K E} {x y t : E} {m d n k a b j p : ℕ}

lemma Rise.strict_step (hu : Rise V b n) (hn : 0 < n) (hv : V.FG) (h1 : 1 ∈ V)
    (l : ℕ) : size V l < size V (l+1) := by
  have := Module.Finite.of_fg (hv.pow l)
  have := Module.Finite.of_fg (hv.pow (l+1))
  by_contra! he
  have hh := Submodule.eq_of_le_of_finrank_eq (higher h1 (Nat.le_succ l))
    (le_antisymm (Submodule.finrank_mono (higher h1 (Nat.le_succ l))) he)
  have cap (i : ℕ) : V^i ≤ V^l := by
    induction i with
    | zero => exact higher h1 (Nat.zero_le _)
    | succ i ih =>
      rw [pow_succ]
      exact (mul_le_mul_left ih V).trans (by rw [←pow_succ,←hh])
  obtain ⟨c,hc⟩ := hu
  let i := size V l + 1
  exact Nat.not_succ_le_self _ ((Nat.le_mul_of_pos_right i hn).trans
    ((hc i).trans (Submodule.finrank_mono (cap _))))

/-- A degree k element cannot lose an entire power when multiplied by a power
of a normalizing coordinate. Otherwise it injects a large filtered piece
into its predecessor, contradicting positive growth. -/
lemma Rise.no_drop (hu : Rise V b n) (hn : 0 < n) (hv : V.FG) (h1 : 1 ∈ V)
    (ht : Reduces V (line K t)) (hx : x ∈ V^k)
    (hlo : t^(m+1) * x ∈ V^m) : x = 0 := by
  by_contra hx0
  obtain ⟨c,hc⟩ := ht.powers
  have hT : t ∈ V := ht.1 (in_line t)
  have hw : (K ∙ x) * tower K t (m+k+1+1) ≤ V^(m+k) := by
    rw [tower,Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu',_,⟨i,rfl⟩,rfl⟩
    have hux : u = x := Set.mem_singleton_iff.mp hu'
    change u * t^i.val ∈ V^(m+k)
    rw [hux]
    by_cases hi : i.val ≤ m
    · apply higher h1 (show k+i.val ≤ m+k by omega)
      rw [pow_add V k i.val]
      exact Submodule.mul_mem_mul hx (V.pow_mem_pow hT _)
    let r := i.val-(m+1)
    rw [mul_comm,show i.val = r+(m+1) by unfold r;omega,pow_add t r (m+1),mul_assoc]
    apply higher h1 (show r+m ≤ m+k by unfold r;omega)
    rw [pow_add V r m]
    exact Submodule.mul_mem_mul (V.pow_mem_pow hT _) hlo
  have hh : (K ∙ x) * V^(m+k+c+1) ≤ V^(m+k+c) := by
    rw [show m+k+c+1=m+k+1+c by omega]
    refine (mul_le_mul_right (hc _) _).trans ?_
    rw [←mul_assoc,pow_add V (m+k) c]
    exact mul_le_mul_left ((mul_le_mul_right (line_power K t _) _).trans hw) _
  have hm : ∀ z ∈ V^(m+k+c+1), LinearMap.mulLeft K x z ∈ V^(m+k+c) :=
    fun z hz => hh (Submodule.mem_span_singleton_mul.mpr ⟨z,hz,rfl⟩)
  let l := (LinearMap.mulLeft K x).restrict hm
  have hi : Function.Injective l := fun _ _ he => Subtype.ext (mul_left_cancel₀ hx0
    (congrArg Subtype.val he))
  have := Module.Finite.of_fg (hv.pow (m+k+c))
  exact (hu.strict_step hn hv h1 (m+k+c)).not_ge (LinearMap.finrank_le_finrank_of_injective hi)

/-- Pack disjoint copies of the k-th filtered piece at stride k+1. -/
lemma Rise.blocks (hu : Rise V b n) (hn : 0 < n) (hv : V.FG) (h1 : 1 ∈ V)
    (ht : Reduces V (line K t)) (k : ℕ) : Rise V (k+1) (size V k) := by
  have ht0 : t ≠ 0 := by
    intro hz
    have h0 := hu.no_drop hn hv h1 ht (k:=1) (m:=0) (x:=1) (by simpa using h1)
      (by simp [hz])
    exact one_ne_zero h0
  have hT := ht.1 (in_line t)
  refine ⟨k,fun i => ?_⟩
  induction i with
  | zero => simp
  | succ i ih =>
    let l := i*(k+1)+k
    let f := (LinearMap.mulLeft K (t^(l+1))).domRestrict (V^k)
    have hi : Function.Injective f := fun _ _ he => Subtype.ext (mul_left_cancel₀
      (pow_ne_zero _ ht0) he)
    have he : V^l ⊓ LinearMap.range f = ⊥ := by
      apply eq_bot_iff.mpr
      rintro z ⟨hz,⟨u,rfl⟩⟩
      have hu' := hu.no_drop hn hv h1 ht u.property (m:=l) hz
      change t^(l+1)*u.val = 0
      rw [hu',mul_zero]
    have hs : V^l ⊔ LinearMap.range f ≤ V^((i+1)*(k+1)+k) := by
      rw [show (i+1)*(k+1)+k=l+1+k by unfold l;rw [Nat.succ_mul];omega]
      apply sup_le (higher h1 (by omega))
      rintro _ ⟨u,rfl⟩
      rw [pow_add V (l+1) k]
      exact Submodule.mul_mem_mul (V.pow_mem_pow hT _) u.property
    have := Module.Finite.of_fg (hv.pow l)
    have := Module.Finite.of_fg (hv.pow k)
    have := Module.Finite.of_fg (hv.pow ((i+1)*(k+1)+k))
    have hh := Submodule.finrank_sup_add_finrank_inf_eq (V^l) (LinearMap.range f)
    rw [he,finrank_bot,add_zero,LinearMap.finrank_range_of_inj hi] at hh
    rw [Nat.succ_mul]
    exact (Nat.add_le_add_right ih _).trans (hh.ge.trans (Submodule.finrank_mono hs))

variable [Infinite K]

theorem rank_blocks [CharP K p] (hp : Nat.Prime p) (hd : d < p)
    (hj : 0 < j) (hk : k ≤ j*d) (hspace : 2*n < (d+1)*(j*d+2))
    (hhigh : 2*n < twice j d (k+1))
    (hv : V.FG) (hg : Generates V) (hr : Strip V y j) (hf : Free K y (j*d+1))
    (ha : 0 < a) (hu : Rise V b a) (hh : size V d ≤ n) (l : ℕ) :
    size V l ≤ (l+1)*k := by
  have hs := lt_of_le_of_lt (Nat.mul_le_mul_left 2 hh) hspace
  obtain ⟨hfd,hdeg⟩ := small_degree hv hg hr hf hs
  have : CharP K⟮y⟯ p := charP_of_injective_algebraMap (algebraMap K K⟮y⟯).injective p
  have : Algebra.IsSeparable K⟮y⟯ E :=
    Bezoutian3Cap7000.CurveK.isSeparable_of_finrank_lt_char hp (hdeg.trans_lt hd)
  have : Finite (IntermediateField K⟮y⟯ E) :=
    Field.finite_intermediateField_of_exists_primitive_element _ _ (Field.exists_primitive_element _ _)
  obtain ⟨t,ht,hi⟩ := normal (z:=y) hv
  rw [sup_eq_right.mpr (Submodule.one_le.mpr hr.one)] at ht hi
  have ht' : t ∈ V := ht.1 (in_line t)
  have ht0 := hu.free ha hv hr.one ht (d+1)
  have hno : ¬Free K⟮t⟯ y (k+1) := by
    intro he
    have hl := room_lower hv hr hj ht' ht0 (Nat.succ_le_succ hk) he
    rw [twice_val hj (Nat.succ_le_succ hk)] at hhigh
    omega
  obtain ⟨r,hrk,hr',_,hy⟩ := first_dep hno
  have he' := complete_power hg hi hr' hy
  have hle := (hu.blocks ha hv hr.one ht l).deg hv hr.one ht (fun i : Fin r => y^i.val) he'
  rw [Fintype.card_fin] at hle
  exact hle.trans (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ hrk))

end
end Koala7059.Spring

namespace Koala7059.Spring
noncomputable section
open Finset Module
open scoped Pointwise Classical IntermediateField
open Koala7054 Koala7054.Slim Koala7054.Slim.Wide
open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z p7000 BaseField)
open Koala7014.Bezout4Cap
open MvPolynomial
variable {r j b m n d k : ℕ} {I P : Ideal Poly3Z} {c x : Cap4}
    {φ : Wider r →ₐ[RatZ] Poly3Z}

local instance : Infinite RatZ :=
  Infinite.of_injective _ (IsFractionRing.injective (Polynomial BaseField) RatZ)
local instance : CharP RatZ p7000 := Bezoutian3Cap7000.charP_ratZ

def used (P : Ideal Poly3Z) (c : Cap4) :=
  finrank RatZ (LinearMap.range (((Ideal.Quotient.mkₐ RatZ P).toLinearMap).comp (room c).subtype))

lemma used_le (ha : Chart (Slim.box j 2) φ) (hl : I ≤ P)
    (hc : leCap4 c (scaleCap4 d (Slim.box j 2))) :
    used P c ≤ affineHilbertFunction (pull φ I) d := by
  let l := ((Ideal.Quotient.liftₐ (pull φ I) ((Ideal.Quotient.mkₐ RatZ P).comp φ)
    (fun y hy => Ideal.Quotient.eq_zero_iff_mem.mpr (hl hy))).toLinearMap).domRestrict
      (quotientDegreeLE (pull φ I) d)
  let f := ((Ideal.Quotient.mkₐ RatZ P).toLinearMap).comp (room c).subtype
  have hs : LinearMap.range f ≤ LinearMap.range l := by
    rintro _ ⟨u,rfl⟩
    obtain ⟨q,hq,he⟩ := ha.pre (room_le hc u.property)
    refine ⟨⟨Ideal.Quotient.mk _ q,mem_quotientDegreeLE.mpr ⟨q,hq,rfl⟩⟩,?_⟩
    exact congrArg (Ideal.Quotient.mk P) he
  exact (Submodule.finrank_mono hs).trans (LinearMap.finrank_range_le l)

def Sparse (P : Ideal Poly3Z) (j k : ℕ) :=
  ∀ l c, leCap4 c (scaleCap4 l (Slim.box j 2)) → used P c ≤ (l+1)*k

theorem sparse [Module.Finite RatZ (Poly3Z ⧸ P)]
    (hj : 2 ≤ j) (hd : d < p7000) (hy : alone P (j*d))
    (hp : P.IsMaximal) (hn : finrank RatZ (Poly3Z ⧸ P) ≤ n)
    (hk : k ≤ j*d) (hspace : 2*n < (d+1)*(j*d+2))
    (hhigh : 2*n < twice j d (k+1))
    (hbad : ¬ Cover (scaleCap4 d (Slim.box j 2)) P) : Sparse P j k := by
  unfold Cover at hbad
  push Not at hbad
  obtain ⟨I,hi,hl,hr⟩ := hbad
  obtain ⟨r,φ,ha⟩ := charts (chamber_box hj)
  have hu : leCap4 unitCap4 (Slim.box j 2) := by simp [leCap4,unitCap4,Slim.box];omega
  have hs := ha.full hu
  obtain ⟨u⟩ := pull_eq hs P
  let e := u.toLinearEquiv
  have : Module.Finite RatZ (Wider r ⧸ pull φ P) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have hph : (pull φ P).IsMaximal := Ideal.comap_isMaximal_of_surjective _ hs
  have hpr : (pull φ I).IsPrime := hi.comap _
  let A := Wider r ⧸ pull φ I
  let E := FractionRing A
  let w := IsScalarTower.toAlgHom RatZ A E
  have hw : Function.Injective w := IsFractionRing.injective A E
  have h₀ : 0 < finrank RatZ (Wider r ⧸ pull φ P) := by
    have := Ideal.Quotient.nontrivial_iff.mpr hph.ne_top
    exact Module.finrank_pos
  have he : ∀ z, ∃ x y, w x / w y = z := by
    intro z
    obtain ⟨x,y,_,he⟩ := IsFractionRing.div_surjective A z
    exact ⟨x,y,he⟩
  obtain ⟨a,ha'⟩ := hs axis
  have hh : size (base w) d ≤ n := by
    rw [base_size hw]
    exact (ha.small (d:=d) hl.le hr ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩).trans hn
  have hlt := pull_lt hs hl
  have hex : ∃ q ∈ pull φ P, q ∉ pull φ I := by
    by_contra! h
    exact hlt.not_ge (fun q hq => h q hq)
  obtain ⟨q,hq,hq'⟩ := hex
  have ht : q ∈ pull φ I ⊔ (pull φ P)^1 := by rw [pow_one];exact Ideal.mem_sup_right hq
  have hR := base_rise hw hph hpr hlt hq' ht (le_refl q.totalDegree)
  intro l c hc
  apply (used_le ha hl.le hc).trans
  rw [←base_size hw]
  exact rank_blocks Bezoutian3Cap7000.prime_p7000 hd (by omega : 0 < j) hk hspace hhigh
    (base_fg w) (base_generate he) (axis_strip ha ha') (axis_free hw hl.le hy ha')
    (Nat.mul_pos (by decide : 0 < 1) h₀) hR hh l

end
end Koala7059.Spring
