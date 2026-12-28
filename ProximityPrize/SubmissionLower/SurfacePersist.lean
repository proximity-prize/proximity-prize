import ProximityPrize.SubmissionLower.SurfaceRank
set_option linter.all false
set_option Elab.async false

section AgMerge_SurfaceCancel
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open Polynomial
open scoped Classical
variable {E R : Type} [Field E] [CommRing R] [Nontrivial R] [Algebra E R] {S : Subalgebra E R}
  {P : Ideal R} {x : R} {A B : Derivation ℤ R R}

private theorem drop_term {L : Type} [CommRing L] [Nontrivial L] {p q : Polynomial L} {n : ℕ}
    (hn : 0 < n) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (hc : p.coeff n = q.coeff n) : (p-q).natDegree < n := by
  suffices hh : (p-q).natDegree ≤ n-1 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_sub,sub_eq_zero]
  rcases eq_or_ne n i with rfl|h
  · exact hc
  rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega),
    coeff_eq_zero_of_natDegree_lt (show q.natDegree < i by omega)]

private theorem pseudo_drop {L : Type} [CommRing L] [Nontrivial L] {p q : Polynomial L}
    (h : p.natDegree ≤ q.natDegree) (hn : 0 < q.natDegree) :
    (C p.leadingCoeff*q - C q.leadingCoeff*(p*Polynomial.X^(q.natDegree-p.natDegree))).natDegree <
      q.natDegree := by
  apply drop_term hn (natDegree_C_mul_le _ _)
    ((natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_))
  · rw [coeff_C_mul,coeff_C_mul,coeff_mul_X_pow',ite_eq_left (by omega),
      Nat.sub_sub_self h,coeff_natDegree,coeff_natDegree,mul_comm]
  rw [natDegree_X_pow];omega

private theorem erase_drop {L : Type} [CommRing L] [Nontrivial L] {p : Polynomial L}
    (hn : 0 < p.natDegree) : (p-C p.leadingCoeff*Polynomial.X^p.natDegree).natDegree < p.natDegree := by
  apply drop_term hn le_rfl ((natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le)
  rw [coeff_C_mul,coeff_X_pow_self,mul_one,coeff_natDegree]

theorem two_derivations (hp : P.IsPrime)
    (ha : ∀ y ∈ S, y ∈ P → A y ∈ P) (hb : ∀ y ∈ S, y ∈ P → B y ∈ P)
    (p q : Polynomial S) (hf : aeval x p ∈ P) (hg : aeval x q ∈ P) :
    A (aeval x p)*B (aeval x q) - A (aeval x q)*B (aeval x p) ∈ P := by
  let e : Polynomial S →ₐ[S] R := aeval x
  let φ := Ideal.Quotient.mk P
  have he (p : Polynomial S) : e (C p.leadingCoeff) ∈ S := by
    rw [show e = aeval x from rfl,aeval_C];exact p.leadingCoeff.property
  let good (p q : Polynomial S) := φ (A (e p))*φ (B (e q)) = φ (A (e q))*φ (B (e p))
  have hprod (D : Derivation ℤ R R) (v w : R) (hw : w ∈ P) :
      φ (D (v*w)) = φ v*φ (D w) := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,
      show φ w = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hw,zero_mul,add_zero]
  have aux (n : ℕ) (u v : Polynomial S) (hu : e u ∈ P) (hv : e v ∈ P)
      (hn : u.natDegree+v.natDegree ≤ n) : good u v := by
    induction n using Nat.strong_induction_on generalizing u v with
    | ind n ih =>
      have step (f g : Polynomial S) (hf : e f ∈ P) (hg : e g ∈ P)
          (hl : f.natDegree+g.natDegree ≤ n) (hle : f.natDegree ≤ g.natDegree) :
          good f g := by
        by_cases hf₀ : f.natDegree = 0
        · have hfs : e f ∈ S := by
            rw [eq_C_of_natDegree_eq_zero hf₀,show e = aeval x from rfl,aeval_C]
            exact (f.coeff 0).property
          unfold good
          rw [show φ (A (e f)) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (ha _ hfs hf),
              show φ (B (e f)) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hb _ hfs hf),
              zero_mul,mul_zero]
        let c := C f.leadingCoeff
        by_cases hlead : e c ∈ P
        · let f' := f-c*Polynomial.X^f.natDegree
          have hdeg : f'.natDegree < f.natDegree := erase_drop (by omega)
          have hf' : e f' ∈ P := by
            unfold f'
            rw [map_sub,map_mul]
            exact Ideal.sub_mem _ hf (Ideal.mul_mem_right _ _ hlead)
          have hh := ih (f'.natDegree+g.natDegree) (by omega) f' g hf' hg le_rfl
          have heq (D : Derivation ℤ R R) (hD : D (e c) ∈ P) :
              φ (D (e f')) = φ (D (e f)) := by
            unfold f'
            rw [map_sub,map_mul,map_sub,map_sub,mul_comm (e c),hprod _ _ _ hlead,
              show φ (D (e c)) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hD,mul_zero,sub_zero]
          unfold good at hh ⊢
          rwa [heq A (ha _ (he f) hlead),heq B (hb _ (he f) hlead)] at hh
        let b := C g.leadingCoeff * Polynomial.X^(g.natDegree-f.natDegree)
        let g' := c*g-b*f
        have hdeg : g'.natDegree < g.natDegree := by
          unfold g' b c
          rw [mul_assoc,mul_comm (Polynomial.X^_) f]
          exact pseudo_drop hle (by omega)
        have hg' : e g' ∈ P := by
          unfold g'
          rw [map_sub,map_mul,map_mul]
          exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hg) (Ideal.mul_mem_left _ _ hf)
        have hh := ih (f.natDegree+g'.natDegree) (by omega) f g' hf hg' le_rfl
        have heq (D : Derivation ℤ R R) :
            φ (D (e g')) = φ (e c)*φ (D (e g)) - φ (e b)*φ (D (e f)) := by
          unfold g'
          rw [map_sub,map_mul,map_mul,map_sub,map_sub,hprod _ _ _ hg,hprod _ _ _ hf]
        unfold good at hh ⊢
        rw [heq A,heq B] at hh
        have hn : φ (e c) ≠ 0 := fun h => hlead (Ideal.Quotient.eq_zero_iff_mem.mp h)
        haveI := hp
        apply mul_left_cancel₀ hn
        linear_combination hh
      rcases le_total u.natDegree v.natDegree with h|h
      · exact step u v hu hv hn h
      exact (step v u hv hu (by omega) h).symm
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub,map_mul,map_mul,sub_eq_zero]
  exact aux _ p q hf hg le_rfl

end Aster71.Trace
end
end AgMerge_SurfaceCancel

section AgMerge_Slateord7_8
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P I : Ideal (MvPolynomial Coord E)}
  {R H : MvPolynomial Coord E} {s v l r : ℕ}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}

theorem sweep_joint_degree (hd : dim I = 2) (hr : Prime R)
    (hm : R ∈ I) (hf : H ∉ Ideal.span {R}) (hg : H ∈ I) :
    affineDegree I ≤ (R.totalDegree:ℚ)*H.totalDegree := by
  have hi := Ideal.isPrime_span_singleton_of_prime hr
  have hi' : dim (Ideal.span {R}) = 3 := by
    have he := natDegree_affineHilbertPolynomial_span_singleton_add_one hr.ne_zero hi.ne_top
    rw [Nat.card_eq_fintype_card,Fintype.card_fin] at he
    exact Nat.succ.inj he
  have h₁ : dim (Ideal.span {R} ⊔ Ideal.span {H}) ≤ 2 :=
    (cut_drop hi hf).trans_eq (by rw [hi'])
  have h₂ : Ideal.span {R} ⊔ Ideal.span {H} ≤ I :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hm)
      ((Ideal.span_singleton_le_iff_mem _).mpr hg)
  have h₃ := (coeff_mono (B:=ordinary E Coord) h₂ h₁).trans
    (coeff_principal hi hi' hf (show (ordinary E Coord).lifts H H.totalDegree from ⟨H,le_rfl,rfl⟩))
  rw [←affineDegree_span_singleton hr.ne_zero,ordinary_coeff hi',ordinary_coeff hd]
  norm_num [Nat.factorial] at h₃ ⊢
  linarith only [h₃]

theorem section_tight {R : MvPolynomial (Fin 3) E} {n c : ℕ} (hr : R ≠ 0) (hc : (c:ℚ) ≤ R.totalDegree) (hc' : c ≤ n/100) :
    99*c*(n:ℚ)^2/200 ≤ (affineHilbertFunction (Ideal.span {R}) n:ℚ) := by
  have h₁ : (100:ℚ)*c ≤ n := by exact_mod_cast (show 100*c ≤ n by omega)
  have h₀ := Nat.cast_nonneg (α:=ℚ) c
  by_cases hh : n < R.totalDegree
  · refine le_trans ?_ (Nat.cast_le.mpr (section_full hr hh))
    rw [choose3]
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (n:ℚ)),sq_nonneg (n:ℚ), Nat.cast_nonneg (α:=ℚ) n, pow_nonneg (Nat.cast_nonneg (α:=ℚ) n) 3]
  rw [affineHilbertFunction_span_singleton hr (by omega : R.totalDegree ≤ n),
    Nat.card_fin,choose3,choose3,Nat.cast_sub (by omega : R.totalDegree ≤ n)]
  have h₂ : (R.totalDegree:ℚ) ≤ n := by exact_mod_cast le_of_not_gt hh
  have he : ((n:ℚ)-R.totalDegree+1)*(n-R.totalDegree+2)*(n-R.totalDegree+3)
      ≤ ((n:ℚ)-c+1)*(n-c+2)*(n-c+3) := by
    gcongr <;> first | apply mul_nonneg <;> linarith | linarith
  have ha : 0 ≤ (n:ℚ)-100*c := by linarith
  have hn := Nat.cast_nonneg (α:=ℚ) n
  linarith only [he, mul_nonneg (mul_nonneg h₀ hn) ha, mul_nonneg h₀ ha,
    sq_nonneg (c:ℚ),pow_nonneg h₀ 3,h₀]

def SpanFits (v r : ℕ) (a b : ℚ) : Prop :=
    (181 ≤ v ∧ 77250 ≤ r ∧ b ≤ 14900*a) ∨
    (175 ≤ v ∧ 77330 ≤ r ∧ b ≤ 14400*a) ∨
    (165 ≤ v ∧ 77540 ≤ r ∧ b ≤ 13230*a) ∨
    (97 ≤ v ∧ 79570 ≤ r ∧ b ≤ 7400*a) ∨
    (55 ≤ v ∧ 77750 ≤ r ∧ b ≤ 4450*a) ∨
    (25 ≤ v ∧ 90320 ≤ r ∧ b ≤ 2225*a)

theorem sweep_window {a b : ℚ} {m : ℕ}
    (ha : 0 < a) (ha' : a ≤ 1800000) (hm : a ≤ 229*m)
    (hb : 40000 ≤ b) (hx : SpanFits v r a b) :
    ∃ n c k j : ℕ, 2*n ≤ k*v ∧ k+j ≤ r ∧ j ≤ 37000 ∧ c ≤ m ∧ c ≤ n/4 ∧
      (n:ℚ)*a < j*b ∧ ((n:ℚ)*b+1 < c*(n:ℚ)^2/3 ∨
        c ≤ n/100 ∧ (n:ℚ)*b+1 < 99*c*(n:ℚ)^2/200) := by
  have hmin : 77250 ≤ r := by rcases hx with h|h|h|h|h|h <;> omega
  by_cases hhi : 900*a ≤ b
  · rcases hx with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
    · by_cases hmid : 11000*a ≤ b
      · refine ⟨6908000,min m 69080,76340,630,by omega,by omega,by decide,
          min_le_left _ _,by omega,?_,?_⟩
        · push_cast;linarith
        right
        refine ⟨by omega,?_⟩
        rcases le_total m 69080 with h|h
        · rw [min_eq_left h];push_cast;linarith
        rw [min_eq_right h];push_cast;linarith
      refine ⟨5100000,min m 51000,58500,5700,by omega,by omega,by decide,
        min_le_left _ _,by omega,?_,?_⟩
      · push_cast;linarith
      right
      refine ⟨by omega,?_⟩
      rcases le_total m 51000 with h|h
      · rw [min_eq_left h];push_cast;linarith
      rw [min_eq_right h];push_cast;linarith
    · by_cases hmid : 11000*a ≤ b
      · refine ⟨6690000,min m 66900,76470,610,by omega,by omega,by decide,
          min_le_left _ _,by omega,?_,?_⟩
        · push_cast;linarith
        right
        refine ⟨by omega,?_⟩
        rcases le_total m 66900 with h|h
        · rw [min_eq_left h];push_cast;linarith
        rw [min_eq_right h];push_cast;linarith
      refine ⟨5100000,min m 51000,58500,5700,by omega,by omega,by decide,
        min_le_left _ _,by omega,?_,?_⟩
      · push_cast;linarith
      right
      refine ⟨by omega,?_⟩
      rcases le_total m 51000 with h|h
      · rw [min_eq_left h];push_cast;linarith
      rw [min_eq_right h];push_cast;linarith
    · by_cases hmid : 2300*a ≤ b
      · refine ⟨6140000,min m 61400,74500,2700,by omega,by omega,by decide,
          min_le_left _ _,by omega,?_,?_⟩
        · push_cast;linarith
        right
        refine ⟨by omega,?_⟩
        rcases le_total m 61400 with h|h
        · rw [min_eq_left h];push_cast;linarith
        rw [min_eq_right h];push_cast;linarith
      refine ⟨1440000,min m 14400,17500,1601,by omega,by omega,by decide,
        min_le_left _ _,by omega,?_,?_⟩
      · push_cast;linarith
      right
      refine ⟨by omega,?_⟩
      rcases le_total m 14400 with h|h
      · rw [min_eq_left h];push_cast;linarith
      rw [min_eq_right h];push_cast;linarith
    · refine ⟨3640000,min m 36400,75100,4100,by omega,by omega,by decide,
        min_le_left _ _,by omega,?_,?_⟩
      · push_cast;linarith
      right
      refine ⟨by omega,?_⟩
      rcases le_total m 36400 with h|h
      · rw [min_eq_left h];push_cast;linarith
      rw [min_eq_right h];push_cast;linarith
    · refine ⟨2065000,min m 20650,75100,2320,by omega,by omega,by decide,
        min_le_left _ _,by omega,?_,?_⟩
      · push_cast;linarith
      right
      refine ⟨by omega,?_⟩
      rcases le_total m 20650 with h|h
      · rw [min_eq_left h];push_cast;linarith
      rw [min_eq_right h];push_cast;linarith
    · refine ⟨1100000,min m 11000,88000,1300,by omega,by omega,by decide,
        min_le_left _ _,by omega,?_,?_⟩
      · push_cast;linarith
      right
      refine ⟨by omega,?_⟩
      rcases le_total m 11000 with h|h
      · rw [min_eq_left h];push_cast;linarith
      rw [min_eq_right h];push_cast;linarith
  let t := min 160000 ⌊9000*b/a⌋₊
  have ht : t ≤ 160000 := min_le_left _ _
  have hta : (t:ℚ)*a ≤ 9000*b :=
    (le_div_iff₀ ha).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
      (Nat.floor_le (by have : 0 < b := (by linarith); positivity)))
  have hlo : 199 ≤ (t:ℚ) := by
    have hh : (199:ℚ) ≤ 9000*b/a := (le_div_iff₀ ha).mpr (by linarith)
    exact_mod_cast (le_min (by decide : 199 ≤ 160000) (Nat.le_floor hh))
  have hm' : 3*b+3 < 4*(t:ℚ)*m ∧ 3*b+3 < 4*(t:ℚ)*t := by
    have hx := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) t)
    rcases le_total 160000 ⌊9000*b/a⌋₊ with hh|hh
    · have he : (t:ℚ) = 160000 := by rw [show t = 160000 from min_eq_left hh];norm_num
      rw [he] at hx ⊢
      constructor <;> linarith
    have hh' := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (9000*b/a))
    rw [show ⌊9000*b/a⌋₊ = t from (min_eq_right hh).symm] at hh'
    have hta' := mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α:=ℚ) t)
    have ht' := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℚ) t)
    constructor <;> linarith
  refine ⟨4*t,min m t,r-37000,37000,?_,by omega,by decide,min_le_left _ _,by omega,?_,?_⟩
  · rcases hx with ⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩
    · exact le_trans (by omega : 2*(4*t) ≤ 39990*181) (Nat.mul_le_mul (by omega) h₁)
    · exact le_trans (by omega : 2*(4*t) ≤ 40060*175) (Nat.mul_le_mul (by omega) h₁)
    · exact le_trans (by omega : 2*(4*t) ≤ 40360*165) (Nat.mul_le_mul (by omega) h₁)
    · exact le_trans (by omega : 2*(4*t) ≤ 42400*97) (Nat.mul_le_mul (by omega) h₁)
    · exact le_trans (by omega : 2*(4*t) ≤ 40750*55) (Nat.mul_le_mul (by omega) h₁)
    exact le_trans (by omega : 2*(4*t) ≤ 52800*25) (Nat.mul_le_mul (by omega) h₁)
  · push_cast; linarith
  left
  have hc : 3*b+3 < 4*(t:ℚ)*(min m t:ℕ) := by
    rcases le_total m t with h|h
    · rw [min_eq_left h];exact hm'.1
    rw [min_eq_right h];exact hm'.2
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hlo,mul_lt_mul_of_pos_left hc (show (0:ℚ)<t by linarith)]

theorem tangent_wide [CharP E 2130706433] [Infinite E] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hi : I.IsPrime) (hd : dim I = 2)
    (hip : I ≤ P) (ht : Tangent D I) (hr : Prime R) (hm : R ∈ I)
    (hr' : pderiv 3 R ≠ 0) (h₀ : R.totalDegree ≤ 229)
    (hh : H ∈ I) (hh' : pderiv 3 H ∉ I)
    (ha : affineDegree I ≤ 1800000)
    (hz : 40000 ≤ affineDegree P) (hx : SpanFits v r (affineDegree I) (affineDegree P))
    (hs : v ≤ s) : Tangent D P := by
  have he := Projection.base_dim hi hd hh hh'
  have hb : (Projection.base I).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨p,hp,hp'⟩ := Projection.prime_surface hb he
  have hp₀ : Projection.lower E p ∈ I := by
    change p ∈ Projection.base I
    rw [hp'];exact Ideal.mem_span_singleton_self _
  have hp₁ : Projection.lower E p ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
  have hbound : affineDegree I ≤ 229*p.totalDegree := by
    apply (sweep_joint_degree hd hr hm (Projection.independent hp₁ (Projection.lower_degree3 _) hr') hp₀).trans
    exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
      (by positivity) (by norm_num)
  obtain ⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩ :=
    sweep_window (affineDegree_pos hi.ne_top) ha hbound hz hx
  have hne : T.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty] at hh
    apply h.excess
    exact load_unit h.dim_eq (by rw [hh,card_empty,Nat.cast_zero]; positivity)
  obtain ⟨z,hz⟩ := hne
  have hsmall := curve_section_bound h.prime h.dim_eq (h.sites z hz) n
  have hlarge : (n:ℚ)*affineDegree P+1 <
      (affineHilbertFunction (Ideal.span {p}) n:ℚ) := by
    rcases hspace with h₀|⟨hd₀,h₀⟩
    · exact h₀.trans_le (section_min hp.ne_zero (Nat.cast_le.mpr hm') hn')
    exact h₀.trans_le (section_tight hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
  rw [affineDegree,show (affineHilbertPolynomial P).natDegree = 1 from h.dim_eq] at hlarge
  norm_num [Nat.factorial] at hlarge
  rw [←hp'] at hlarge
  have hrank := ((Nat.cast_le.mpr (Projection.base_bound P n) :
      (affineHilbertFunction (Projection.base P) n:ℚ) ≤ affineHilbertFunction P n).trans
      hsmall).trans_lt hlarge
  have hsub : Projection.base I ≤ Projection.base P := fun _ hg => hip hg
  obtain ⟨g,hg,hg',hdg⟩ := shrink_section hsub (Nat.cast_lt.mp hrank)
  let L := Projection.lower E g
  have hdg' : L.totalDegree ≤ n := (totalDegree_rename_le _ _).trans hdg
  have hcost : Tariff B s v L k := by
    have hk : 2*n ≤ k*s := hn.trans (Nat.mul_le_mul_left k hs)
    have hk' : 2*n ≤ k*v := hn
    constructor
    · rw [h.speeds.first]
      exact WeightCap.of_total (by omega)
    rw [h.speeds.second]
    have hcap : WeightCap (fun i : Fin 3 => i.val) (g.totalDegree*2) g :=
      weight_ordinary (k:=2) (fun i : Fin 3 => show i.val ≤ 2 by omega) g
    apply (hcap.mono (show g.totalDegree*2 ≤ k*v by omega)).substitute (Projection.lower E).toRingHom
    · intro x
      change WeightCap Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
      rw [rename_C];exact WeightCap.const _
    intro i
    change WeightCap Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
    rw [rename_X];exact WeightCap.var _
  have hc' : Still D P j₁ L := h.still hcost (t:=1) (by decide) (by omega)
    (fun z hz => thick_one.mpr (h.sites z hz L hg)) hc.samples hc.deriv
  apply trace_tangent hi hd hip h.prime h.dim_eq ht (show L ∉ I from hg') hc' (by omega)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
    (affineDegree_pos hi.ne_top).le) ht'

end Aster71.Trace
end
end AgMerge_Slateord7_8

section AgMerge_SurfaceLift
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P : Ideal (MvPolynomial Coord E)}
  {F G : MvPolynomial Coord E} {s v l r : ℕ} {i : Coord} {w : Set Coord}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}

theorem present (h : G ∈ supported E (insert i w)) :
    ∃ p : Polynomial (supported E w), Polynomial.aeval (MvPolynomial.X i) p = G := by
  rw [supported_eq_adjoin_X,Set.image_insert_eq] at h
  induction h using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl|hy
    · exact ⟨Polynomial.X, Polynomial.aeval_X _⟩
    have hy' : y ∈ supported E w := Algebra.subset_adjoin hy
    exact ⟨Polynomial.C ⟨y,hy'⟩,Polynomial.aeval_C ..⟩
  | algebraMap a =>
    exact ⟨Polynomial.C ⟨_,(supported E w).algebraMap_mem a⟩,Polynomial.aeval_C ..⟩
  | add x y _ _ ha hb =>
    obtain ⟨p,rfl⟩ := ha
    obtain ⟨q,rfl⟩ := hb
    exact ⟨p+q,map_add ..⟩
  | mul x y _ _ ha hb =>
    obtain ⟨p,rfl⟩ := ha
    obtain ⟨q,rfl⟩ := hb
    exact ⟨p*q,map_mul ..⟩

theorem insert_variable (hp : P.IsPrime)
    (hw : ∀ g ∈ supported E w, g ∈ P → D g ∈ P)
    (hi : i ∉ w) (hf : F ∈ supported E (insert i w))
    (hfp : F ∈ P) (hfa : pderiv i F ∉ P) (hfd : D F ∈ P) :
    ∀ g ∈ supported E (insert i w), g ∈ P → D g ∈ P := by
  intro g hg hgp
  let A := Derivation.restrictScalars ℤ (pderiv i : Derivation E (MvPolynomial Coord E) _)
  have ha : ∀ y ∈ supported E w, y ∈ P → A y ∈ P := by
    intro y hy _
    change pderiv i y ∈ P
    rw [pderiv_eq_zero_of_notMem_vars (fun h => hi (mem_supported.mp hy h))]
    exact Ideal.zero_mem _
  obtain ⟨p,rfl⟩ := present hf
  obtain ⟨q,rfl⟩ := present hg
  have hu := two_derivations hp ha hw p q hfp hgp
  have hh := Ideal.add_mem _ hu (Ideal.mul_mem_left _ (A (Polynomial.aeval (MvPolynomial.X i) q)) hfd)
  rw [sub_add_cancel] at hh
  exact (hp.mem_or_mem hh).resolve_left hfa

theorem base_vanish (hp : P.IsPrime) {x y : Coord → E} (hx : x ∈ zeroLocus E P)
    (hy : y ∈ zeroLocus E P) (hne : x 0 ≠ y 0)
    (h : G ∈ supported E {0}) (hg : G ∈ P) : G = 0 := by
  have h₀ : MvPolynomial.X 0 - MvPolynomial.C (x 0) ∉ P := by
    intro hm
    have hh := hy _ hm
    rw [map_sub,aeval_X,aeval_C,sub_eq_zero] at hh
    exact hne hh.symm
  have he : ∀ i ∈ G.vars, i = 0 := fun _ hi => mem_supported.mp h hi
  rw [←diagonal_only he] at hg ⊢
  generalize diagonal G = p at hg ⊢
  induction p using WellFounded.induction (measure Polynomial.natDegree).wf with
  | h p ih =>
    by_cases hzero : p = 0
    · rw [hzero,map_zero]
    have hval := hx _ hg
    have hc : (aeval x).comp (Polynomial.aeval (R:=E) (MvPolynomial.X (σ:=Coord) (R:=E) 0)) =
        Polynomial.aeval (x 0) := by ext; simp
    have he' : Polynomial.eval (x 0) p = 0 := by
      rw [←Polynomial.coe_aeval_eq_eval,←hc];exact hval
    obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr he'
    have hne' : q ≠ 0 := fun h => hzero (by rw [hq,h,mul_zero])
    have hd : q.natDegree < p.natDegree := by
      rw [hq,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hne',Polynomial.natDegree_X_sub_C];omega
    rw [hq,map_mul,map_sub,Polynomial.aeval_X,Polynomial.aeval_C] at hg ⊢
    rw [ih q hd ((hp.mem_or_mem hg).resolve_left h₀),mul_zero]
end Aster71.Trace
end
end AgMerge_SurfaceLift

section AgMerge_SurfaceSmall
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P : Ideal (MvPolynomial Coord E)}
  {F G : MvPolynomial Coord E} {s v l r : ℕ} {i : Coord} {w : Set Coord}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}

theorem on_pair (hp : P.IsPrime) (hd : dim P = 1) {x : Coord → E} (hx : x ∈ zeroLocus E P)
    (hz : affineDegree P ≤ 40000) (hi : i ≠ 0) :
    ∃ G ∈ P, G ∈ supported E {i,0} ∧ G ≠ 0 ∧ G.totalDegree ≤ 80000 := by
  let a : Fin 2 → Coord := ![i,0]
  have hinj : Function.Injective a := by
    intro u v he
    fin_cases u <;> fin_cases v
    · rfl
    · exact (hi he).elim
    · exact (hi he.symm).elim
    · rfl
  let L := rename (R:=E) a
  let f := Ideal.quotientMapₐ P L (bot_le : (⊥ : Ideal (MvPolynomial (Fin 2) E)) ≤ P.comap L)
  let V := quotientDegreeLE (⊥ : Ideal (MvPolynomial (Fin 2) E)) 80000
  let g := f.toLinearMap.domRestrict V
  have hr : LinearMap.range g ≤ quotientDegreeLE P 80000 := by
    rintro _ ⟨⟨q,hq⟩,rfl⟩
    obtain ⟨p,hp',rfl⟩ := mem_quotientDegreeLE.mp hq
    exact mk_mem_quotientDegreeLE ((totalDegree_rename_le a p).trans hp')
  have hn : ¬ Function.Injective g := by
    intro h'
    have hb : affineHilbertFunction (⊥ : Ideal (MvPolynomial (Fin 2) E)) 80000 ≤
        affineHilbertFunction P 80000 :=
      LinearMap.finrank_le_finrank_of_injective
        (f:=g.codRestrict (quotientDegreeLE P 80000) (fun v => hr ⟨v,rfl⟩))
        (fun _ _ hh => h' (congrArg Subtype.val hh))
    have he := curve_section_bound hp hd hx 80000
    rw [affineDegree,show (affineHilbertPolynomial P).natDegree = 1 from hd] at hz
    rw [affineHilbertFunction_bot,Nat.card_fin,Nat.choose_two_right] at hb
    have ht : (3200120001:ℚ) ≤ affineHilbertFunction P 80000 := by exact_mod_cast hb
    norm_num [Nat.factorial] at hz he
    linarith only [ht,he,hz]
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨⟨q,hq⟩,he,hn⟩ := hn
  obtain ⟨p,hp',rfl⟩ := mem_quotientDegreeLE.mp hq
  refine ⟨L p,Ideal.Quotient.eq_zero_iff_mem.mp he,mem_supported.mpr ?_,?_,
    (totalDegree_rename_le a p).trans hp'⟩
  · intro z hz
    obtain ⟨k,_,rfl⟩ := mem_image.mp (vars_rename a p hz)
    fin_cases k <;> simp [a]
  · intro hh
    have h₀ := (map_eq_zero_iff _ (rename_injective a hinj)).mp hh
    exact hn (Subtype.ext (show Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial (Fin 2) E)) p = 0 by rw [h₀,map_zero]))

theorem pair_rel [CharP E 2130706433] (hp : P.IsPrime)
    {x y : Coord → E} (hx : x ∈ zeroLocus E P) (hy : y ∈ zeroLocus E P)
    (hne : x 0 ≠ y 0) (h : G ∈ supported E {i,0}) (hg : G ∈ P)
    (h₀ : G ≠ 0) (hd : G.totalDegree ≤ 80000) :
    ∃ F ∈ P, F ∈ supported E {i,0} ∧ F.totalDegree ≤ 80000 ∧ pderiv i F ∉ P := by
  induction G using WellFounded.induction (measure totalDegree).wf with
  | h G ih =>
    by_cases hv : i ∈ G.vars
    · by_cases hl : pderiv i G ∈ P
      · have hne' := active_partial (show G.totalDegree < 2130706433 by omega) hv
        have hl' : pderiv i G ∈ supported E {i,0} :=
          mem_supported.mpr (fun _ hu => mem_supported.mp h (partial_vars hu))
        have ht : 0 < G.totalDegree := (Nat.pos_of_ne_zero
          (mem_vars_iff_degreeOf_ne_zero.mp hv)).trans_le (degreeOf_le_totalDegree ..)
        have he := ordinary_partial G i
        exact ih _ (show (pderiv i G).totalDegree < G.totalDegree by omega)
          hl' hl hne' (by omega)
      exact ⟨G,hg,h,hd,hl⟩
    apply (h₀ (base_vanish hp hx hy hne (mem_supported.mpr ?_) hg)).elim
    intro k hk
    rcases mem_supported.mp h hk with rfl|hh
    · exact (hv hk).elim
    exact hh

theorem tangent_small [CharP E 2130706433] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hz : affineDegree P ≤ 40000)
    (hs : 96 ≤ s) (hv : 96 ≤ v) (hf : 78750 ≤ r) (hl : l ≤ r)
    (hj : Set.InjOn (fun z => j z 0) (T : Set K)) : Tangent D P := by
  have hmany : 1 < T.card := by
    by_contra! h'
    apply h.excess
    have he : 1 ≤ (r:ℚ)/l := by
      rw [le_div_iff₀ (by exact_mod_cast h.speeds.pos),one_mul]
      exact_mod_cast hl
    exact load_unit h.dim_eq ((show (T.card:ℚ) ≤ 1 by exact_mod_cast h').trans he)
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hmany
  have hm : j x 0 ≠ j y 0 := fun he => hne (hj hx hy he)
  have hu : ∀ w : Finset Coord, ∀ g ∈ supported E (insert 0 (w:Set Coord)), g ∈ P → D g ∈ P := by
    intro w
    induction w using Finset.induction_on with
    | empty =>
      intro g hg hgp
      rw [Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord) = {0} by ext; simp] at hg
      rw [base_vanish h.prime (h.sites _ hx) (h.sites _ hy) hm hg hgp,map_zero]
      exact Ideal.zero_mem _
    | @insert i w hi ih =>
      rw [coe_insert,Set.insert_comm]
      by_cases hed : i = 0
      · subst i
        simpa using ih
      let u := insert (0:Coord) (w:Set Coord)
      have hw₀ : (0:Coord) ∈ u := Set.mem_insert _ _
      have hi' : i ∉ u := by simp [u,hi,hed]
      obtain ⟨g,hg,hwg,hg₀,hdg⟩ := on_pair h.prime h.dim_eq (h.sites _ hx) hz hed
      obtain ⟨f,hf',hfw,hfd,hfp⟩ :=
        pair_rel h.prime (h.sites _ hx) (h.sites _ hy) hm hwg hg hg₀ hdg
      have hd := h.impose hc hf' (k:=2500) (n:=2) (by omega) (by omega) (by omega)
      have hh : f ∈ supported E (insert i u) :=
        supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
      exact insert_variable h.prime ih hi' hh hf' hfp (hd 1 (by decide))
  intro g hg
  exact hu univ g (mem_supported.mpr (by simp)) hg

end Aster71.Trace
end
end AgMerge_SurfaceSmall

section AgMerge_Slateord7_7
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P : Ideal (MvPolynomial Coord E)}
  {F G : MvPolynomial Coord E} {s v l r : ℕ} {i : Coord} {w : Set Coord}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}

theorem tangent_lower [CharP E 2130706433] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hz : affineDegree P ≤ 40000)
    (hs : 25 ≤ s) (hv : 25 ≤ v) (hf : 77250 ≤ r) (hl : l ≤ r)
    (hj : Set.InjOn (fun z => j z 0) (T : Set K)) : Tangent D P := by
  have hmany : 1 < T.card := by
    by_contra! h'
    apply h.excess
    have he : 1 ≤ (r:ℚ)/l := by
      rw [le_div_iff₀ (by exact_mod_cast h.speeds.pos),one_mul]
      exact_mod_cast hl
    exact load_unit h.dim_eq ((show (T.card:ℚ) ≤ 1 by exact_mod_cast h').trans he)
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hmany
  have hm : j x 0 ≠ j y 0 := fun he => hne (hj hx hy he)
  have hu : ∀ w : Finset Coord, ∀ g ∈ supported E (insert 0 (w:Set Coord)), g ∈ P → D g ∈ P := by
    intro w
    induction w using Finset.induction_on with
    | empty =>
      intro g hg hgp
      rw [Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord) = {0} by ext; simp] at hg
      rw [base_vanish h.prime (h.sites _ hx) (h.sites _ hy) hm hg hgp,map_zero]
      exact Ideal.zero_mem _
    | @insert i w hi ih =>
      rw [coe_insert,Set.insert_comm]
      by_cases hed : i = 0
      · subst i
        simpa using ih
      let u := insert (0:Coord) (w:Set Coord)
      have hw₀ : (0:Coord) ∈ u := Set.mem_insert _ _
      have hi' : i ∉ u := by simp [u,hi,hed]
      obtain ⟨g,hg,hwg,hg₀,hdg⟩ := on_pair h.prime h.dim_eq (h.sites _ hx) hz hed
      obtain ⟨f,hf',hfw,hfd,hfp⟩ :=
        pair_rel h.prime (h.sites _ hx) (h.sites _ hy) hm hwg hg hg₀ hdg
      have hd := h.impose hc hf' (k:=9600) (n:=2) (by omega) (by omega) (by omega)
      have hh : f ∈ supported E (insert i u) :=
        supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
      exact insert_variable h.prime ih hi' hh hf' hfp (hd 1 (by decide))
  intro g hg
  exact hu univ g (mem_supported.mpr (by simp)) hg

end Aster71.Trace
end
end AgMerge_Slateord7_7

section AgMerge_Slateord7_22
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}

namespace Trace
def pulse (v : ℕ) := if 181 ≤ v then 77263 else if 175 ≤ v then 77342 else if 165 ≤ v then 77552 else if 97 ≤ v then 79588 else if 55 ≤ v then 82651 else 90333
def bound (v : ℕ) := if 181 ≤ v then 14900 else if 175 ≤ v then 14400 else if 165 ≤ v then 13230 else if 97 ≤ v then 7400 else if 55 ≤ v then 4450 else 2225
theorem base_pulse (v : ℕ) : 77250 ≤ pulse v ∧ pulse v ≤ 90333 := by
  unfold pulse
  split_ifs <;> omega

theorem use_pulse {v : ℕ} {a b : ℚ} (hv : 25 ≤ v) (he : b ≤ (bound v:ℚ)*a) :
    SpanFits v (pulse v) a b := by
  unfold bound at he
  unfold pulse
  split
  · rename_i h
    rw [ite_eq_left h] at he
    exact Or.inl ⟨h,by decide,by simpa using he⟩
  rename_i ha₁
  rw [ite_eq_right ha₁] at he
  right
  split
  · rename_i h
    rw [ite_eq_left h] at he
    exact Or.inl ⟨h,by decide,by simpa using he⟩
  rename_i ha₀
  rw [ite_eq_right ha₀] at he
  right
  split
  · rename_i h
    rw [ite_eq_left h] at he
    exact Or.inl ⟨h,by decide,by simpa using he⟩
  rename_i h₀
  rw [ite_eq_right h₀] at he
  right
  split
  · rename_i h
    rw [ite_eq_left h] at he
    exact Or.inl ⟨h,by decide,by simpa using he⟩
  rename_i h
  rw [ite_eq_right h] at he
  split
  · rename_i h'
    rw [ite_eq_left h'] at he
    exact Or.inr (Or.inl ⟨h',by decide,by simpa using he⟩)
  rename_i h'
  rw [ite_eq_right h'] at he
  exact Or.inr (Or.inr ⟨hv,by decide,by simpa using he⟩)

theorem degree_budget {v : ℕ} :
    74968*456 ≤ (pulse v-74968)*bound v := by
  unfold pulse bound
  split_ifs <;> decide
/-- The residual plane after fixing the degree-nine factor has slope at most 164.
The determinant charge can use this smaller degree. -/
def slim (s v : ℕ) := if s ≤ 164 ∧ 55 ≤ v ∧ v < 97 then 77750 else pulse v
theorem slim_base (s v : ℕ) : 77250 ≤ slim s v ∧ slim s v ≤ 90333 := by
  unfold slim
  split
  · decide
  exact base_pulse _
theorem slim_span {s v : ℕ} {a b : ℚ} (hv : 25 ≤ v) (he : b ≤ (bound v:ℚ)*a) :
    SpanFits v (slim s v) a b := by
  unfold slim
  split
  · rename_i h
    have hu : bound v = 4450 := by unfold bound;split_ifs <;> omega
    rw [hu] at he
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.1,by decide,by simpa using he⟩))))
  exact use_pulse hv he
theorem slim_budget {s v : ℕ} (hs : s ≤ 456) : 74968*s ≤ (slim s v-74968)*bound v := by
  unfold slim
  split
  · have hu : bound v = 4450 := by unfold bound;split_ifs <;> omega
    rw [hu]; omega
  exact (Nat.mul_le_mul_left _ hs).trans degree_budget

end Trace

open Trace in
theorem Trace.long_fit [CharP E 2130706433] {c₀ : ℕ} (h : Trace B₀ D T j₀ l s v₀ c₀)
    {i : Coord} (hjet : JetData f ι u d j₀ T i n) (h₀ : M.value = 0)
    (hreg : ∀ z ∈ T, M.Regular d (j₀ z))
    (h₁ : M.Small B₀.S s) (h₂ : M.Small B₀.T v₀)
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n) (hmax : r.surface ≤ 74968)
    (hs : v₀ ≤ s) (hv : 25 ≤ v₀) (hq : 77250 ≤ c₀ ∧ c₀ ≤ 90333)
    (hs' : 74968*s ≤ (c₀-74968)*bound v₀)
    (hspan : ∀ a b : ℚ, b ≤ (bound v₀:ℚ)*a → SpanFits v₀ c₀ a b) (hl : l ≤ 49584)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 1800000) (hle : G ≤ D)
    (ht : Tangent (M.differential d) G)
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 229)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G)
    (hcheck : M.check d b ι u n r.x ∉ G) :
    M.check d b ι u n r.x ∈ D ∧
      Tangent (M.differential d) D := by
  let H := M.check d b ι u n r.x
  obtain ⟨hb,hx,hx',_⟩ := hr.bounds
  have h' : b.d ≤ r.x := by omega
  have hfee : Tariff B₀ s v₀ H (r.wt b.d) :=
    ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
  have hc := Motion.controlled h₁ h₂ hreg
  have hc' := hr.charges.1
  generalize hδ : (18740:ℕ) = δ at hc' hb
  let t := r.x-δ
  have ht' : 0 < t := by unfold t;omega

  have hlen : (c₀-74968)*t < 2130706433 := by
    have ht₀ : t ≤ 37236 := by unfold t;omega
    exact lt_of_le_of_lt (Nat.mul_le_mul (show c₀-74968 ≤ 15614 by omega) ht₀) (by decide)
  have hw : r.wt b.d ≤ 74968*t :=
    hc'.le.trans (Nat.mul_le_mul_right t hmax)
  have hstill : Still (M.differential d) D ((c₀-74968)*t) H :=
    h.still hfee ht' (by
      have he : 74968*t+(c₀-74968)*t=t*c₀ := by
        rw [← Nat.add_mul,Nat.add_sub_of_le (show 74968 ≤ c₀ by omega),Nat.mul_comm]
      rw [←he]
      exact Nat.add_le_add_right hw _) (hjet.check hreg h₀ b hδ (by omega) hn)
      (fun z hz => Tangent.thickened (hreg z hz).velocity _) hc.deriv
  have htotal : 0 < (c₀-74968)*t := Nat.mul_pos (by omega) ht'
  refine ⟨by simpa using hstill 0 htotal,?_⟩
  by_cases hz : affineDegree D ≤ 40000
  · exact h.tangent_lower hc hz (hv.trans hs) hv (by omega) (by omega) hjet.values
  by_cases hmid : affineDegree D ≤ (bound v₀:ℚ)*affineDegree G
  · exact h.tangent_wide hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
      (le_of_not_ge hz) (hspan _ _ hmid) hs
  refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
  have hcost : H.totalDegree ≤ (c₀-74968)*t*bound v₀ := by
    have hh := hfee.first
    rw [h.speeds.first] at hh
    exact (total_of_cap hh).trans ((Nat.mul_le_mul_right s hw).trans (by
      have hbudget := Nat.mul_le_mul_right t hs'
      rw [Nat.mul_right_comm 74968 s, Nat.mul_right_comm (c₀-74968) (bound v₀)] at hbudget
      exact hbudget))
  calc
    _ ≤ (((c₀-74968)*t*bound v₀:ℕ):ℚ)*affineDegree G :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
    _ = (((c₀-74968)*t:ℕ):ℚ)*((bound v₀:ℚ)*affineDegree G) := by push_cast;ring
    _ < _ := mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by exact_mod_cast htotal)

open Trace in
theorem Trace.wide_long [CharP E 2130706433] (h : Trace B₀ D T j₀ l s v₀ (pulse v₀))
    {i : Coord} (hjet : JetData f ι u d j₀ T i n) (h₀ : M.value = 0)
    (hreg : ∀ z ∈ T, M.Regular d (j₀ z))
    (h₁ : M.Small B₀.S s) (h₂ : M.Small B₀.T v₀)
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n) (hmax : r.surface ≤ 74968)
    (hs : v₀ ≤ s) (hv : 25 ≤ v₀) (hs' : s ≤ 456) (hl : l ≤ 49584)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 1800000) (hle : G ≤ D)
    (ht : Tangent (M.differential d) G)
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 229)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G)
    (hcheck : M.check d b ι u n r.x ∉ G) :
    M.check d b ι u n r.x ∈ D ∧
      Tangent (M.differential d) D  :=
  h.long_fit hjet h₀ hreg h₁ h₂ hr hn hmax hs hv (base_pulse v₀)
    ((Nat.mul_le_mul_left _ hs').trans degree_budget) (fun _ _ => use_pulse hv)
    hl hp hd hgd hle ht hU hU' hU'' hdeg hR hR' hcheck

open Trace in
theorem Trace.slim_long [CharP E 2130706433] (h : Trace B₀ D T j₀ l s v₀ (slim s v₀))
    {i : Coord} (hjet : JetData f ι u d j₀ T i n) (h₀ : M.value = 0)
    (hreg : ∀ z ∈ T, M.Regular d (j₀ z))
    (h₁ : M.Small B₀.S s) (h₂ : M.Small B₀.T v₀)
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n) (hmax : r.surface ≤ 74968)
    (hs : v₀ ≤ s) (hv : 25 ≤ v₀) (hs' : s ≤ 456) (hl : l ≤ 49584)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 1800000) (hle : G ≤ D)
    (ht : Tangent (M.differential d) G)
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 229)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G)
    (hcheck : M.check d b ι u n r.x ∉ G) :
    M.check d b ι u n r.x ∈ D ∧
      Tangent (M.differential d) D  :=
  h.long_fit hjet h₀ hreg h₁ h₂ hr hn hmax hs hv (slim_base s v₀)
    (slim_budget hs') (fun _ _ => slim_span hv)
    hl hp hd hgd hle ht hU hU' hU'' hdeg hR hR' hcheck

end Aster71
end
end AgMerge_Slateord7_22

set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}

theorem Trace.long [CharP E 2130706433] (h : Trace B₀ D T j₀ l s v₀ 79000)
    {i : Coord} (hjet : JetData f ι u d j₀ T i n) (h₀ : M.value = 0)
    (hreg : ∀ z ∈ T, M.Regular d (j₀ z))
    (h₁ : M.Small B₀.S s) (h₂ : M.Small B₀.T v₀)
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n) (hmax : r.surface ≤ 74968)
    (hs : 96 ≤ s) (hv : 96 ≤ v₀) (hs' : s ≤ 438) (hl : l ≤ 49584)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 1610000) (hle : G ≤ D)
    (ht : Tangent (M.differential d) G)
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 210)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G)
    (hcheck : M.check d b ι u n r.x ∉ G) :
    M.check d b ι u n r.x ∈ D ∧
      Tangent (M.differential d) D := by
  let H := M.check d b ι u n r.x
  obtain ⟨hb,hx,hx',_⟩ := hr.bounds
  have h' : b.d ≤ r.x := by omega
  have hfee : Tariff B₀ s v₀ H (r.wt b.d) :=
    ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
  have hc := Motion.controlled h₁ h₂ hreg
  have hc' := hr.charges.1
  generalize hδ : (18740:ℕ) = δ at hc' hb
  let t := r.x-δ
  have ht' : 0 < t := by unfold t;omega
  have hlen : 4032*t < 2130706433 := by unfold t;omega
  have hw : r.wt b.d ≤ 74968*t :=
    hc'.le.trans (Nat.mul_le_mul_right t hmax)
  have hstill : Still (M.differential d) D (4032*t) H :=
    h.still hfee ht' (by omega) (hjet.check hreg h₀ b hδ (by omega) hn)
      (fun z hz => Tangent.thickened (hreg z hz).velocity _) hc.deriv
  refine ⟨by simpa using hstill 0 (by omega),?_⟩
  by_cases hz : affineDegree D ≤ 40000
  · exact h.tangent_small hc hz hs hv (by decide) (by omega) hjet.values
  by_cases hmid : affineDegree D ≤ 8150*affineDegree G
  · exact h.tangent_mid hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
      (le_of_not_ge hz) hmid hs hv (by decide)
  refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
  have hcost : H.totalDegree ≤ 4032*t*8150 := by
    have hh := hfee.first
    rw [h.speeds.first] at hh
    exact (total_of_cap hh).trans ((Nat.mul_le_mul hw hs').trans (by omega))
  calc
    _ ≤ ((4032*t*8150:ℕ):ℚ)*affineDegree G :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
    _ = ((4032*t:ℕ):ℚ)*(8150*affineDegree G) := by push_cast;ring
    _ < _ := mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by positivity)

end Aster71
end
