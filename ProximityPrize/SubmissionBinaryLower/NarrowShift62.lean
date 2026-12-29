import ProximityPrize.SubmissionBinaryLower.NarrowPrefix67
import ProximityPrize.SubmissionBinaryLower.Joint32Lift71
import ProximityPrize.SubmissionBinaryLower.LevelBalance71
import ProximityPrize.SubmissionBinaryLower.HighLayer71
import ProximityPrize.SubmissionBinaryLower.CubeLayer71
import ProximityPrize.SubmissionBinaryLower.MassCancelG69
import ProximityPrize.SubmissionBinaryLower.GridPlusG69
import ProximityPrize.SubmissionBinaryLower.AffineRank71
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5400
namespace ProximityPrize.SubmissionBinaryLower.ucG.uvA
open Polynomial ucw uoI ujy
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
private theorem uq5_G (e : ℕ) [PerfectRing F 2] (i : ℕ) (p : F[X]) :
    ∃ q : F[X], residue (2 ^ e) i p = Polynomial.X ^ i * q ^ (2 ^ e) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ea⟩ := hp; obtain ⟨b, eb⟩ := hq
    exact ⟨a + b, by rw [residue_add, ea, eb, add_pow_char_pow _ _ 2, mul_add]⟩
  | monomial n c =>
    have hq0 : (2 ^ e : ℕ) ≠ 0 := pow_ne_zero e (by decide)
    by_cases eq : n % 2 ^ e = i
    . have h : residue (2 ^ e) i (monomial n c) = monomial n c := by
        ext j; by_cases k : n = j
        . subst j; simp [coeff_residue, eq]
        . simp [coeff_residue, coeff_monomial, k]
      let z := ((frobeniusEquiv F 2).symm^[e]) c
      have d : z ^ (2 ^ e) = c := iterate_frobeniusEquiv_symm_pow_p_pow F 2 c e
      refine ⟨C z * Polynomial.X ^ (n / 2 ^ e), ?_⟩
      have hdiv : i + n / 2 ^ e * 2 ^ e = n := by
        have := Nat.div_add_mod n (2 ^ e); rw [Nat.mul_comm, eq] at this; omega
      rw [h, <- C_mul_X_pow_eq_monomial, mul_pow, <- map_pow, d, <- pow_mul, mul_left_comm, <- pow_add, hdiv]
    . refine ⟨0, ?_⟩
      rw [zero_pow hq0, mul_zero]
      ext j; by_cases k : n = j
      . subst j; simp [coeff_residue, eq]
      . simp [coeff_residue, coeff_monomial, k]
private def projectG (q i : ℕ) (p : F[X][X]) : F[X][X] :=
  AddMonoidAlgebra.ofCoeff (p.coeff.filter (fun n => n % q = i))
private theorem uAWW_G (q i : ℕ) (p : F[X][X]) (n : ℕ) :
    (projectG q i p).coeff n = if n % q = i then p.coeff n else 0 := by
  rw [projectG, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]
private theorem uAkl_G (q i : ℕ) (p r : F[X][X]) :
    projectG q i (p + r) = projectG q i p + projectG q i r := by
  ext n; simp only [uAWW_G, coeff_add]; split_ifs <;> simp
private theorem uBCQ_G (q i : ℕ) (a : F[X]) (p : F[X][X]) :
    projectG q i (C a * p) = C a * projectG q i p := by
  ext n; simp only [uAWW_G, coeff_C_mul]; split_ifs <;> simp
private theorem uDAP_G (q i : ℕ) (p : F[X][X]) :
    projectG q i (X ^ q * p) = X ^ q * projectG q i p := by
  ext n; simp only [uAWW_G, coeff_X_pow_mul']
  by_cases hle : q <= n
  . have hmod : (n - q) % q = n % q := by
      rw [<- Nat.add_mod_right (n - q) q, Nat.sub_add_cancel hle]
    by_cases hi : n % q = i <;> simp [hle, hi, hmod]
  . simp [hle]
private theorem uBCS_G (e i : ℕ) {p : F[X][X]} (dv : (X + C X) ^ (2 ^ e) ∣ p) :
    (projectG (2 ^ e) i p).eval X = 0 := by
  obtain ⟨v, rfl⟩ := dv
  rw [add_pow_char_pow _ _ 2, add_mul, <- map_pow, uAkl_G, uDAP_G, uBCQ_G]
  simp [CharTwo.add_self_eq_zero]
private theorem uBCR_G (q i : ℕ) (p a : F[X]) :
    (projectG q i (C a * here p)).eval X = a * residue q i p := by
  have eq : projectG q i (here p) = here (residue q i p) := by
    ext n; simp only [uAWW_G, here, coeff_map, coeff_residue]; split_ifs <;> simp
  rw [uBCQ_G, eq, eval_mul, eval_C, here, eval_map, eval₂_C_X]
private theorem swapHere (p : F[X]) : Bivariate.swap (here p) = C p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [here, Polynomial.map_add, map_add] at *; rw [hp, hq]
  | monomial j x =>
    rw [<- C_mul_X_pow_eq_monomial]
    simp only [here, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      map_mul, map_pow, Bivariate.swap_C_C, Bivariate.swap_Y]
private theorem swapStep (p : F[X]) : Bivariate.swap (step p) = step p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [step, here, Polynomial.map_add, add_comp, map_add] at *; rw [hp, hq]
  | monomial j x =>
    rw [<- C_mul_X_pow_eq_monomial]
    simp only [step, here, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      mul_comp, C_comp, pow_comp, X_comp, map_mul, map_pow, map_add, Bivariate.swap_C_C,
      Bivariate.swap_Y, Bivariate.swap_C, add_comm]
private theorem swapCoeff (p : F[X][X]) (i j : ℕ) :
    ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | monomial m c =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : m = i <;> by_cases hj : n = j <;> simp [coeff_monomial, Finsupp.single_apply, *]
private theorem allShift_G (q : ℕ) {R : Finset F} (P : F[X][X])
    (small : (Bivariate.swap P).natDegree < R.card)
    (zero : ∀ x ∈ R, X ^ q ∣ P.map (evalRingHom x)) :
    (X + C X) ^ q ∣ taylorAlgHom X P := by
  have u : X ^ q ∣ P := by
    apply X_pow_dvd_iff.mpr; intro j hj
    apply vanish_on _ R
    . apply lt_of_le_of_lt _ small
      apply natDegree_le_iff_coeff_eq_zero.mpr; intro i hi
      rw [<- swapCoeff, coeff_eq_zero_of_natDegree_lt hi, coeff_zero]
    . intro x hx
      have h := X_pow_dvd_iff.mp (zero x hx) j hj
      simpa using h
  simpa using _root_.map_dvd (taylorAlgHom X) u
variable {S : Source F} {p h l : F[X]}
private def locG (a b : ℕ) (w : Fin (a + 1) -> Fin (b + 1) -> F[X]) (e p h l : F[X]) : F[X][X] :=
  ∑ i, ∑ j, step (w i j) * (C e * here h + C p) ^ i.val * C e ^ (a - i.val) * here l ^ j.val
private theorem locG_deg {a b : ℕ} {w : Fin (a + 1) -> Fin (b + 1) -> F[X]} {e : F[X]} {k d : ℕ}
    (dw : ∀ i j, (w i j).natDegree <= k) (de : e.natDegree <= d) (dp : p.natDegree <= d) :
    (Bivariate.swap (locG a b w e p h l)).natDegree <= k + a * d := by
  simp only [locG, map_sum, map_mul, map_add, map_pow, swapStep, swapHere, Bivariate.swap_C]
  apply natDegree_sum_le_of_forall_le; intro i _
  apply natDegree_sum_le_of_forall_le; intro j _
  have m : (here e * C h + here p).natDegree <= d :=
    (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans
      (by rw [natDegree_C, add_zero]; exact (here_deg e).trans de)) ((here_deg p).trans dp))
  apply natDegree_mul_le.trans
  rw [natDegree_pow, natDegree_C, mul_zero, add_zero]
  apply natDegree_mul_le.trans
  rw [natDegree_pow]
  apply (Nat.add_le_add natDegree_mul_le (Nat.mul_le_mul_left _ ((here_deg e).trans de))).trans
  rw [natDegree_pow]
  apply (Nat.add_le_add_right (Nat.add_le_add ((step_deg _).trans (dw i j)) (Nat.mul_le_mul_left _ m)) _).trans
  rw [add_assoc, <- add_mul, show i.val + (a - i.val) = a by have := i.isLt; omega]
private theorem evalLocG {A : Type} [CommRing A] (σ : F →+* A) (x y : A) (a b : ℕ)
    (w : Fin (a + 1) -> Fin (b + 1) -> F[X]) (e p h l : F[X]) :
    see σ y x (locG a b w e p h l) =
    ∑ i, ∑ j, (w i j).eval₂ σ (x + y) * (e.eval₂ σ x * h.eval₂ σ y + p.eval₂ σ x) ^ i.val *
      (e.eval₂ σ x) ^ (a - i.val) * (l.eval₂ σ y) ^ j.val := by
  simp only [locG, map_sum, map_mul, map_add, map_pow, see_here, see_step, see_eval, add_comm]
private theorem locG_zero (e D a b : ℕ) {w : Fin (a + 1) -> Fin (b + 1) -> F[X]}
    (f : Frame S (2 ^ e) D h l p)
    (rel : (∑ i, ∑ j, w i j * h ^ i.val * S.U ^ j.val * (S.e ^ (2 ^ e)) ^ (b - j.val)) = 0)
    (x : F) (hx : S.J.eval x = 0 /\ S.U.eval x = 0 /\ S.e.eval x ≠ 0) :
    X ^ (2 ^ e) ∣ (locG a b w S.e p h l).map (evalRingHom x) := by
  let I := Ideal.span ({(X : F[X]) ^ (2 ^ e)} : Set F[X])
  let A := F[X] ⧸ I
  let q : F[X] →+* A := Ideal.Quotient.mk I
  rw [<- Ideal.mem_span_singleton, <- Ideal.Quotient.eq_zero_iff_mem]
  change q _ = 0
  rcases subsingleton_or_nontrivial A with hs | ht
  . exact Subsingleton.elim _ _
  letI : Nontrivial A := ht
  let σ : F →+* A := q.comp C
  let y := q X
  let α := σ x
  haveI : CharP A 2 := charP_of_injective_ringHom σ.injective 2
  have nil : y ^ (2 ^ e) = 0 := by
    unfold y; rw [<- map_pow]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
  have ev (t : F[X]) : t.eval₂ σ α = σ (t.eval x) := eval₂_at_apply _ _
  have hu : IsUnit (S.e.eval₂ σ α) := by rw [ev]; exact (isUnit_iff_ne_zero.mpr hx.2.2).map σ
  have hj : S.e.eval₂ σ α * h.eval₂ σ α = p.eval₂ σ α := by
    have z : S.J.eval₂ σ α = 0 := by rw [ev, hx.1, map_zero]
    rw [f.ej, eval₂_add, eval₂_mul, mul_comm] at z
    simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
  have hh : S.e.eval₂ σ α * h.eval₂ σ y + p.eval₂ σ α = S.e.eval₂ σ α * h.eval₂ σ (α + y) := by
    rw [f.high A σ α y, <- hj, mul_add, add_comm]
  have u : S.U.eval₂ σ (α + y) = l.eval₂ σ y * (S.e.eval₂ σ α) ^ (2 ^ e) := by
    have z : S.U.eval₂ σ α = 0 := by rw [ev, hx.2.1, map_zero]
    rw [f.eu, f.len, eval₂_add, eval₂_mul, eval₂_pow, eval₂_pow] at z
    rw [f.eu, f.len, eval₂_add, eval₂_mul, eval₂_pow, eval₂_pow, f.low A σ α y,
      step_pow σ α y e nil, step_pow σ α y e nil]
    linear_combination z
  have evQ : (q.comp (mapRingHom (evalRingHom x))) = (see σ y α) := by
    ext <;> simp [see, σ, α, y]
  change (q.comp (mapRingHom (evalRingHom x))) (locG a b w S.e p h l) = 0
  rw [evQ, evalLocG, hh]
  apply (hu.pow (2 ^ e * b)).mul_right_inj.mp
  rw [mul_zero]
  have vv := congrArg (eval₂RingHom σ (α + y)) rel
  simp only [map_zero, map_sum, map_mul, map_pow, coe_eval₂RingHom, u, step_pow σ α y e nil] at vv
  rw [<- mul_zero ((S.e.eval₂ σ α) ^ a), <- vv]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [mul_pow, mul_pow]
  have ri : i.val + (a - i.val) = a := by have := i.isLt; omega
  have rj : j.val + (b - j.val) = b := by have := j.isLt; omega
  generalize (S.e.eval₂ σ α) = v
  have i2 : v ^ i.val * v ^ (a - i.val) = v ^ a := by rw [<- pow_add, ri]
  have j2 : (v ^ (2 ^ e)) ^ j.val * (v ^ (2 ^ e)) ^ (b - j.val) = v ^ (2 ^ e * b) := by
    rw [<- pow_add, rj, <- pow_mul]
  linear_combination (w i j).eval₂ σ (α + y) * (h.eval₂ σ (α + y)) ^ i.val * (l.eval₂ σ y) ^ j.val *
    (v ^ (2 ^ e * b) * i2 - v ^ a * j2)
private theorem undo (p : F[X]) : taylorAlgHom X (step p) = here p := by
  change taylor X (taylor X (here p)) = _
  rw [taylor_taylor, CharTwo.add_self_eq_zero, taylor_zero]
private theorem spread (p : F[X]) (add : AddPoly p) :
    taylorAlgHom X (here p) = C p + here p := by
  have a := add (F[X][X]) (C.comp C) (C X) X
  have b : eval₂RingHom ((C : F[X] →+* F[X][X]).comp C) (C X) =
    C.comp (RingHom.id F[X]) := by ext <;> simp
  have c : eval₂RingHom ((C : F[X] →+* F[X][X]).comp C) X = mapRingHom C := by ext <;> simp
  have d : eval₂RingHom ((C : F[X] →+* F[X][X]).comp C) (C X + X) =
    (taylorAlgHom X).toRingHom.comp (mapRingHom C) := by
    have et (v : F[X][X]) : (taylorAlgHom X) v = taylor X v := rfl
    ext <;> simp [et, taylor_apply, add_comm]
  exact (DFunLike.congr_fun d p).symm.trans (a.trans
    (congrArg₂ (· + ·) (DFunLike.congr_fun b p) (DFunLike.congr_fun c p)))
private theorem interpG (e D a b c k mult : ℕ) {R : Finset F}
    (f : Frame S (2 ^ e) D h l p) (rt : Joint S R)
    (dh : h.natDegree = D) (hD : 0 < D) (de : S.e.natDegree <= c) (dp : p.natDegree <= c)
    (hm : 0 < mult) (hml : mult <= 2 ^ e)
    (hcnt : (a * c + k + 1) * mult < (a + 1) * ((b + 1) * (k + 1)))
    (hclear : ∀ w : Fin (a + 1) -> Fin (b + 1) -> F[X],
      (∀ i j, (w i j).natDegree <= k) ->
      (∑ i, ∑ j, w i j * h ^ i.val * S.U ^ j.val * (S.e ^ (2 ^ e)) ^ (b - j.val)) = 0 ->
      ∀ i j, w i j = 0) :
    mult * R.card <= a * D + b * S.U.natDegree + k := by
  have top := f.top
  have ax := f.u4e dh hD c (max_le de dp)
  obtain ⟨_, _, pu, pv⟩ := f.pack le_rfl
  let B (z : Fin (a + 1) × Fin (b + 1) × Fin (k + 1)) : F[X] :=
    h ^ z.1.val * S.U ^ z.2.1.val * (S.e ^ (2 ^ e)) ^ (b - z.2.1.val) * X ^ z.2.2.val
  have pk (z) : Packed S a (b * S.ℓ) (a * c + k) (B z) := by
    have p1 : Packed S a 0 (a * c) (h ^ z.1.val) := by
      have q := (ax.1.pow (a - z.1.val)).mul (ax.2.pow z.1.val)
      have hz : z.1.val <= a := Nat.lt_succ_iff.mp z.1.isLt
      rw [one_pow, one_mul, mul_one, mul_one, mul_zero, mul_zero, zero_add,
        <- add_mul, Nat.sub_add_cancel hz] at q
      exact q
    have p2 : Packed S 0 (b * S.ℓ) 0 (S.U ^ z.2.1.val * (S.e ^ (2 ^ e)) ^ (b - z.2.1.val)) := by
      have q := (pu.pow z.2.1.val).mul (pv.pow (b - z.2.1.val))
      have hz : z.2.1.val <= b := Nat.lt_succ_iff.mp z.2.1.isLt
      rw [mul_zero, mul_zero, zero_add, <- add_mul, Nat.add_sub_of_le hz, f.len] at q
      rw [f.len]; exact q
    simpa only [B, add_zero, zero_add, <- mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
      (c' := a * c + k) (by have := z.2.2.isLt; omega)
  have deg (z) : (B z).natDegree <= a * D + b * S.U.natDegree + k := by
    have d1 : (h ^ z.1.val).natDegree <= a * D := by
      rw [natDegree_pow, dh]; exact Nat.mul_le_mul_right D (Nat.lt_succ_iff.mp z.1.isLt)
    have d2 : (S.U ^ z.2.1.val * (S.e ^ (2 ^ e)) ^ (b - z.2.1.val)).natDegree <= b * S.U.natDegree := by
      apply natDegree_mul_le.trans
      rw [natDegree_pow, natDegree_pow, natDegree_pow]
      have hse : 2 ^ e * S.e.natDegree <= S.U.natDegree := by omega
      have h1 : (b - z.2.1.val) * (2 ^ e * S.e.natDegree) <= (b - z.2.1.val) * S.U.natDegree :=
        Nat.mul_le_mul_left _ hse
      have h2 : z.2.1.val + (b - z.2.1.val) = b := Nat.add_sub_of_le (Nat.lt_succ_iff.mp z.2.1.isLt)
      calc z.2.1.val * S.U.natDegree + (b - z.2.1.val) * (2 ^ e * S.e.natDegree)
          <= z.2.1.val * S.U.natDegree + (b - z.2.1.val) * S.U.natDegree := Nat.add_le_add_left h1 _
        _ = b * S.U.natDegree := by rw [<- add_mul, h2]
    unfold B
    rw [mul_assoc (h ^ z.1.val) (S.U ^ z.2.1.val)]
    exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add d1 d2))
      (by rw [natDegree_X_pow]; have := z.2.2.isLt; omega))
  have good (w : Fin (a + 1) × Fin (b + 1) × Fin (k + 1) -> F) (nz : w ≠ 0) :
      (∑ z, C (w z) * B z) ≠ 0 := by
    intro hz
    let r (i : Fin (a + 1)) (j : Fin (b + 1)) : F[X] := row (fun t : Fin (k + 1) => w (i, j, t))
    have van : (∑ i, ∑ j, r i j * h ^ i.val * S.U ^ j.val * (S.e ^ (2 ^ e)) ^ (b - j.val)) = 0 := by
      rw [<- hz, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro i _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro j _
      unfold r row
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro t _
      unfold B; ring
    have zr := hclear r (fun _ _ => row_deg _) van
    apply nz; funext ⟨i, j, t⟩
    exact row_zero (fun t : Fin (k + 1) => w (i, j, t)) (zr i j) t
  have cnt : (a * c + k + 1) * mult < Fintype.card (Fin (a + 1) × Fin (b + 1) × Fin (k + 1)) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using hcnt
  obtain ⟨Q, qn, qd, cut⟩ := interpolateWith S B a (b * S.ℓ) (a * c + k) mult _ pk deg good
    (by rw [f.len]; exact hml) cnt
  have hdiv : a * D + b * S.U.natDegree + k < ((a * D + b * S.U.natDegree + k) / mult + 1) * mult := by
    rw [add_mul, one_mul, Nat.mul_comm _ mult]
    have h1 := Nat.div_add_mod (a * D + b * S.U.natDegree + k) mult
    have h2 := Nat.mod_lt (a * D + b * S.U.natDegree + k) hm
    omega
  have bound : Cut S ((a * D + b * S.U.natDegree + k) / mult) := ⟨mult, hm, Q, qn, qd.trans_lt hdiv, cut⟩
  exact (Nat.mul_le_mul_left mult (cut_card bound rt)).trans (Nat.mul_div_le _ _)
private abbrev IndepG (q : ℕ) (e r L : F[X]) : Prop :=
  ∀ a b c d f g h i j : F[X],
    a ^ q * e ^ 2 + b ^ q * r * e + c ^ q * r ^ 2 + d ^ q * L * e ^ 2 + f ^ q * L * r * e +
      g ^ q * L * r ^ 2 + h ^ q * L ^ 2 * e ^ 2 + i ^ q * L ^ 2 * r * e + j ^ q * L ^ 2 * r ^ 2 = 0 ->
    a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ f = 0 /\ g = 0 /\ h = 0 /\ i = 0 /\ j = 0
def Independent (e r L : F[X]) : Prop :=
  ∀ a b c d f g h i j : F[X],
    a ^ 256 * e ^ 2 + b ^ 256 * r * e + c ^ 256 * r ^ 2 + d ^ 256 * L * e ^ 2 + f ^ 256 * L * r * e +
      g ^ 256 * L * r ^ 2 + h ^ 256 * L ^ 2 * e ^ 2 + i ^ 256 * L ^ 2 * r * e + j ^ 256 * L ^ 2 * r ^ 2 = 0 ->
    a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ f = 0 /\ g = 0 /\ h = 0 /\ i = 0 /\ j = 0
def Independent128 (e r L : F[X]) : Prop :=
  ∀ a b c d f g h i j : F[X],
    a ^ 128 * e ^ 2 + b ^ 128 * r * e + c ^ 128 * r ^ 2 + d ^ 128 * L * e ^ 2 + f ^ 128 * L * r * e +
      g ^ 128 * L * r ^ 2 + h ^ 128 * L ^ 2 * e ^ 2 + i ^ 128 * L ^ 2 * r * e + j ^ 128 * L ^ 2 * r ^ 2 = 0 ->
    a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ f = 0 /\ g = 0 /\ h = 0 /\ i = 0 /\ j = 0
private def expand (e r L a b c d f g h i j : F[X]) : F[X][X] :=
  C (e ^ 2) * here a + C (r * e) * here b + C (r ^ 2) * here c +
  C (L * e ^ 2) * here d + C (L * r * e) * here f + C (L * r ^ 2) * here g +
  C (L ^ 2 * e ^ 2) * here h + C (L ^ 2 * r * e) * here i + C (L ^ 2 * r ^ 2) * here j
private theorem kill_G (e : ℕ) [PerfectRing F 2] {ep r L : F[X]} (ind : IndepG (2 ^ e) ep r L)
    (a b c d f g h i j : F[X])
    (van : (X + C X) ^ (2 ^ e) ∣ expand ep r L a b c d f g h i j) :
    a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ f = 0 /\ g = 0 /\ h = 0 /\ i = 0 /\ j = 0 := by
  have hq0 : (2 ^ e : ℕ) ≠ 0 := pow_ne_zero e (by decide)
  have pass (t : ℕ) :
      residue (2 ^ e) t a = 0 /\ residue (2 ^ e) t b = 0 /\ residue (2 ^ e) t c = 0 /\
      residue (2 ^ e) t d = 0 /\ residue (2 ^ e) t f = 0 /\ residue (2 ^ e) t g = 0 /\
      residue (2 ^ e) t h = 0 /\ residue (2 ^ e) t i = 0 /\ residue (2 ^ e) t j = 0 := by
    have z := uBCS_G e t van
    simp only [expand, uAkl_G, eval_add, uBCR_G] at z
    obtain ⟨a', ha⟩ := uq5_G e t a; obtain ⟨b', hb⟩ := uq5_G e t b; obtain ⟨c', hc⟩ := uq5_G e t c
    obtain ⟨d', hd⟩ := uq5_G e t d; obtain ⟨f', hf⟩ := uq5_G e t f; obtain ⟨g', hg⟩ := uq5_G e t g
    obtain ⟨h', hh⟩ := uq5_G e t h; obtain ⟨i', hi⟩ := uq5_G e t i; obtain ⟨j', hj⟩ := uq5_G e t j
    rw [ha, hb, hc, hd, hf, hg, hh, hi, hj] at z ⊢
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := ind a' b' c' d' f' g' h' i' j' (by
      apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R := F)))
      linear_combination z)
    simp [zero_pow hq0]
  have eq (v : F[X]) (z : ∀ t, residue (2 ^ e) t v = 0) : v = 0 := by
    ext n; simpa using congrArg (fun p : F[X] => p.coeff n) (z (n % 2 ^ e))
  exact ⟨eq a (fun t => (pass t).1), eq b (fun t => (pass t).2.1), eq c (fun t => (pass t).2.2.1),
    eq d (fun t => (pass t).2.2.2.1), eq f (fun t => (pass t).2.2.2.2.1),
    eq g (fun t => (pass t).2.2.2.2.2.1), eq h (fun t => (pass t).2.2.2.2.2.2.1),
    eq i (fun t => (pass t).2.2.2.2.2.2.2.1), eq j (fun t => (pass t).2.2.2.2.2.2.2.2)⟩
private theorem ident {e : F[X]} (w : Fin 3 -> Fin 3 -> F[X]) (hh : AddPoly h) (ll : AddPoly l) :
    taylorAlgHom X (locG 2 2 w e p h l) =
    expand e (e * h + p) l
      (w 0 0 + w 1 0 * h + w 2 0 * h ^ 2 + w 0 1 * l + w 1 1 * h * l + w 2 1 * h ^ 2 * l + w 0 2 * l ^ 2 + w 1 2 * h * l ^ 2 + w 2 2 * h ^ 2 * l ^ 2)
      (w 1 0 + w 1 1 * l + w 1 2 * l ^ 2) (w 2 0 + w 2 1 * l + w 2 2 * l ^ 2)
      (w 0 1 + w 1 1 * h + w 2 1 * h ^ 2) (w 1 1) (w 2 1)
      (w 0 2 + w 1 2 * h + w 2 2 * h ^ 2) (w 1 2) (w 2 2) := by
  have ct (v : F[X]) : taylorAlgHom X (C v) = C v := taylor_C _ _
  simp only [locG, Nat.reduceAdd, map_sum, map_mul, map_add, map_pow, ct, undo, spread _ hh, spread _ ll,
    Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero,
    show (2 : ℕ) - 1 = 1 by decide, Nat.sub_self, pow_zero, pow_one, mul_one]
  simp only [expand, here, map_add, map_mul, map_pow, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, add_pow_char _ _ 2]
  ring_nf
  simp only [CharTwo.two_eq_zero, mul_zero, add_zero, zero_add]
private theorem clearGrid_G (e D : ℕ) [PerfectRing F 2] {R : Finset F} (f : Frame S (2 ^ e) D h l p)
    (rt : Joint S R) (c k : ℕ) (big : k + 2 * c < R.card) (de : S.e.natDegree <= c) (dp : p.natDegree <= c)
    (ind : IndepG (2 ^ e) S.e (S.e * h + p) l)
    (w : Fin 3 -> Fin 3 -> F[X]) (dw : ∀ i j, (w i j).natDegree <= k)
    (van : (∑ i, ∑ j, w i j * h ^ i.val * S.U ^ j.val * (S.e ^ (2 ^ e)) ^ (2 - j.val)) = 0) :
    ∀ i j, w i j = 0 := by
  have dv := allShift_G (2 ^ e) (locG 2 2 w S.e p h l) ((locG_deg dw de dp).trans_lt big)
    (fun x hx => locG_zero e D 2 2 f van x (rt _ hx))
  rw [ident w f.high f.low] at dv
  obtain ⟨a, b, c0, d, u, v, g, i, j⟩ := kill_G e ind _ _ _ _ _ _ _ _ _ dv
  simp only [u, v, i, j, zero_mul, add_zero] at b c0 d g
  simp only [u, v, i, j, b, c0, d, g, zero_mul, add_zero] at a
  intro s t
  fin_cases s <;> fin_cases t <;> first | exact a | exact b | exact c0 | exact d | exact u | exact v | exact g | exact i | exact j
theorem uBCD [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
    (rt : Joint S R) (dh : h.natDegree = 8192) (lo : 8192 <= S.U.natDegree) (hi : S.U.natDegree <= 14975)
    (ind : Independent S.e (S.e * h + p) l) :
    8 * R.card <= 17312 + 2 * S.U.natDegree := by
  by_cases small : R.card <= 1044
  . omega
  have top := f.top
  have h1 := interpG 8 8192 2 2 58 928 8 f rt dh (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)
    (clearGrid_G 8 8192 f rt 58 928 (by omega) (by omega) (by omega) ind)
  omega
theorem price [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
    (rt : Joint S R) (dh : h.natDegree = 8192) (lo : 8192 <= S.U.natDegree) (hi : S.U.natDegree <= 14080)
    (ind : Independent S.e (S.e * h + p) l) :
    3 * R.card <= 4550 + S.U.natDegree := by
  have step := uBCD f rt dh lo (by omega) ind; omega
theorem uBCD75 [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
    (rt : Joint S R) (dh : h.natDegree = 8192) (lo : 8192 <= S.U.natDegree) (hi : S.U.natDegree <= 14976)
    (ind : Independent S.e (S.e * h + p) l) :
    8 * R.card <= 17312 + 2 * S.U.natDegree := by
  by_cases small : R.card <= 1044
  . omega
  have top := f.top
  have h1 := interpG 8 8192 2 2 58 928 8 f rt dh (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)
    (clearGrid_G 8 8192 f rt 58 928 (by omega) (by omega) (by omega) ind)
  omega
theorem uBCD75_lo [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
    (rt : Joint S R) (dh : h.natDegree = 8192) (lo : 8192 <= S.U.natDegree) (hi : S.U.natDegree <= 9856)
    (ind : Independent S.e (S.e * h + p) l) :
    4 * R.card <= 8496 + S.U.natDegree := by
  by_cases small : R.card <= 1044
  . omega
  have top := f.top
  have h1 := interpG 8 8192 2 2 38 608 8 f rt dh (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)
    (clearGrid_G 8 8192 f rt 38 608 (by omega) (by omega) (by omega) ind)
  omega
theorem uBCD75_dyn [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
    (rt : Joint S R) (dh : h.natDegree = 8192)
    (ind : Independent S.e (S.e * h + p) l) :
    128 * R.card <= 262144 + 33 * S.U.natDegree := by
  let c := S.U.natDegree / 256
  by_cases small : R.card <= 18 * c
  . unfold c at small; omega
  have top := f.top
  have h1 := interpG 8 8192 2 2 c (16 * c) 8 f rt dh (by decide) (by unfold c; omega) (by unfold c; omega)
    (by decide) (by decide) (by omega)
    (clearGrid_G 8 8192 f rt c (16 * c) (by omega) (by unfold c; omega) (by unfold c; omega) ind)
  unfold c at h1; omega
theorem uBCD75_128 [PerfectRing F 2] {R : Finset F} (f : Frame S 128 16384 h l p)
    (rt : Joint S R) (dh : h.natDegree = 16384)
    (ind : Independent128 S.e (S.e * h + p) l) :
    64 * R.card <= 262144 + 17 * S.U.natDegree := by
  let c := S.U.natDegree / 128
  by_cases small : R.card <= 18 * c
  . unfold c at small; omega
  have top := f.top
  have h1 := interpG 7 16384 2 2 c (16 * c) 8 f rt dh (by decide) (by unfold c; omega) (by unfold c; omega)
    (by decide) (by decide) (by omega)
    (clearGrid_G 7 16384 f rt c (16 * c) (by omega) (by unfold c; omega) (by unfold c; omega) ind)
  unfold c at h1; omega
private abbrev U56G (q : ℕ) (e r L : F[X]) : Prop :=
  ∀ a b c d f g h i : F[X],
    a ^ q * e ^ 3 + b ^ q * r * e ^ 2 + c ^ q * r ^ 2 * e + d ^ q * r ^ 3 +
      f ^ q * L * e ^ 3 + g ^ q * L * r * e ^ 2 + h ^ q * L * r ^ 2 * e + i ^ q * L * r ^ 3 = 0 ->
    a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ f = 0 /\ g = 0 /\ h = 0 /\ i = 0
def u56 (e r L : F[X]) : Prop :=
  ∀ a b c d f g h i : F[X],
    a ^ 256 * e ^ 3 + b ^ 256 * r * e ^ 2 + c ^ 256 * r ^ 2 * e + d ^ 256 * r ^ 3 +
      f ^ 256 * L * e ^ 3 + g ^ 256 * L * r * e ^ 2 + h ^ 256 * L * r ^ 2 * e + i ^ 256 * L * r ^ 3 = 0 ->
    a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ f = 0 /\ g = 0 /\ h = 0 /\ i = 0
def u56_128 (e r L : F[X]) : Prop :=
  ∀ a b c d f g h i : F[X],
    a ^ 128 * e ^ 3 + b ^ 128 * r * e ^ 2 + c ^ 128 * r ^ 2 * e + d ^ 128 * r ^ 3 +
      f ^ 128 * L * e ^ 3 + g ^ 128 * L * r * e ^ 2 + h ^ 128 * L * r ^ 2 * e + i ^ 128 * L * r ^ 3 = 0 ->
    a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ f = 0 /\ g = 0 /\ h = 0 /\ i = 0
private def uATM (e r L a b c d f g h i : F[X]) : F[X][X] :=
  C (e ^ 3) * here a + C (r * e ^ 2) * here b + C (r ^ 2 * e) * here c + C (r ^ 3) * here d +
  C (L * e ^ 3) * here f + C (L * r * e ^ 2) * here g + C (L * r ^ 2 * e) * here h + C (L * r ^ 3) * here i
private theorem kill31_G (e : ℕ) [PerfectRing F 2] {ep r L : F[X]} (ind : U56G (2 ^ e) ep r L)
    (a b c d f g h i : F[X])
    (van : (X + C X) ^ (2 ^ e) ∣ uATM ep r L a b c d f g h i) :
    a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ f = 0 /\ g = 0 /\ h = 0 /\ i = 0 := by
  have hq0 : (2 ^ e : ℕ) ≠ 0 := pow_ne_zero e (by decide)
  have pass (t : ℕ) :
      residue (2 ^ e) t a = 0 /\ residue (2 ^ e) t b = 0 /\ residue (2 ^ e) t c = 0 /\
      residue (2 ^ e) t d = 0 /\ residue (2 ^ e) t f = 0 /\ residue (2 ^ e) t g = 0 /\
      residue (2 ^ e) t h = 0 /\ residue (2 ^ e) t i = 0 := by
    have z := uBCS_G e t van
    simp only [uATM, uAkl_G, eval_add, uBCR_G] at z
    obtain ⟨a', ha⟩ := uq5_G e t a; obtain ⟨b', hb⟩ := uq5_G e t b; obtain ⟨c', hc⟩ := uq5_G e t c
    obtain ⟨d', hd⟩ := uq5_G e t d; obtain ⟨f', hf⟩ := uq5_G e t f; obtain ⟨g', hg⟩ := uq5_G e t g
    obtain ⟨h', hh⟩ := uq5_G e t h; obtain ⟨i', hi⟩ := uq5_G e t i
    rw [ha, hb, hc, hd, hf, hg, hh, hi] at z ⊢
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := ind a' b' c' d' f' g' h' i' (by
      apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R := F)))
      linear_combination z)
    simp [zero_pow hq0]
  have eq (v : F[X]) (z : ∀ t, residue (2 ^ e) t v = 0) : v = 0 := by
    ext n; simpa using congrArg (fun p : F[X] => p.coeff n) (z (n % 2 ^ e))
  exact ⟨eq a (fun t => (pass t).1), eq b (fun t => (pass t).2.1), eq c (fun t => (pass t).2.2.1),
    eq d (fun t => (pass t).2.2.2.1), eq f (fun t => (pass t).2.2.2.2.1),
    eq g (fun t => (pass t).2.2.2.2.2.1), eq h (fun t => (pass t).2.2.2.2.2.2.1),
    eq i (fun t => (pass t).2.2.2.2.2.2.2)⟩
private theorem uCN6 {e : F[X]} (w : Fin 4 -> Fin 2 -> F[X]) (hh : AddPoly h) (ll : AddPoly l) :
    taylorAlgHom X (locG 3 1 w e p h l) =
    uATM e (e * h + p) l
      (w 0 0 + w 1 0 * h + w 2 0 * h ^ 2 + w 3 0 * h ^ 3 + w 0 1 * l + w 1 1 * h * l + w 2 1 * h ^ 2 * l + w 3 1 * h ^ 3 * l)
      (w 1 0 + w 3 0 * h ^ 2 + w 1 1 * l + w 3 1 * h ^ 2 * l)
      (w 2 0 + w 3 0 * h + w 2 1 * l + w 3 1 * h * l)
      (w 3 0 + w 3 1 * l)
      (w 0 1 + w 1 1 * h + w 2 1 * h ^ 2 + w 3 1 * h ^ 3)
      (w 1 1 + w 3 1 * h ^ 2) (w 2 1 + w 3 1 * h) (w 3 1) := by
  have ct (v : F[X]) : taylorAlgHom X (C v) = C v := taylor_C _ _
  simp only [locG, Nat.reduceAdd, map_mul, map_add, map_pow, ct, undo, spread _ hh, spread _ ll,
    Fin.sum_univ_four, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 by rfl, Nat.sub_zero,
    show (3 : ℕ) - 1 = 2 by decide, show (3 : ℕ) - 2 = 1 by decide, Nat.sub_self, pow_zero, pow_one, mul_one]
  have cube (x y : F[X][X]) : (x + y) ^ 3 = x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 := by
    rw [pow_succ, add_pow_char _ _ 2]; ring
  simp only [uATM, here, map_add, map_mul, map_pow, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, cube, add_pow_char _ _ 2]
  ring_nf
  simp only [show (3 : F[X][X]) = 1 by linear_combination (CharTwo.two_eq_zero (R := F[X][X])),
    CharTwo.two_eq_zero, mul_zero, add_zero, zero_add, mul_one]
private theorem uBdg_G (e D : ℕ) [PerfectRing F 2] {R : Finset F} (f : Frame S (2 ^ e) D h l p)
    (rt : Joint S R) (c k : ℕ) (big : k + 3 * c < R.card) (de : S.e.natDegree <= c) (dp : p.natDegree <= c)
    (ind : U56G (2 ^ e) S.e (S.e * h + p) l)
    (w : Fin 4 -> Fin 2 -> F[X]) (dw : ∀ i j, (w i j).natDegree <= k)
    (van : (∑ i, ∑ j, w i j * h ^ i.val * S.U ^ j.val * (S.e ^ (2 ^ e)) ^ (1 - j.val)) = 0) :
    ∀ i j, w i j = 0 := by
  have dv := allShift_G (2 ^ e) (locG 3 1 w S.e p h l) ((locG_deg dw de dp).trans_lt big)
    (fun x hx => locG_zero e D 3 1 f van x (rt _ hx))
  rw [uCN6 w f.high f.low] at dv
  obtain ⟨a, b, c0, d, u, v, g, i⟩ := kill31_G e ind _ _ _ _ _ _ _ _ dv
  simp only [i, zero_mul, add_zero] at d v g
  simp only [i, d, v, g, zero_mul, add_zero] at b c0 u
  simp only [i, d, v, g, b, c0, u, zero_mul, add_zero] at a
  intro s t
  fin_cases s <;> fin_cases t <;> first | exact a | exact b | exact c0 | exact d | exact u | exact v | exact g | exact i
theorem uBCA75 [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
    (rt : Joint S R) (dh : h.natDegree = 8192) (lo : 12288 <= S.U.natDegree) (hi : S.U.natDegree <= 14080)
    (ind : u56 S.e (S.e * h + p) l) :
    7 * R.card <= 25731 + S.U.natDegree := by
  by_cases small : R.card <= 1320
  . omega
  have top := f.top
  have h1 := interpG 8 8192 3 1 55 1155 7 f rt dh (by decide) (by omega) (by omega) (by decide) (by decide) (by decide)
    (uBdg_G 8 8192 f rt 55 1155 (by omega) (by omega) (by omega) ind)
  omega
theorem uBCA [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
    (rt : Joint S R) (dh : h.natDegree = 8192) (lo : 12288 <= S.U.natDegree) (hi : S.U.natDegree <= 14080)
    (ind : u56 S.e (S.e * h + p) l) :
    3 * R.card <= 4550 + S.U.natDegree := by
  have step := uBCA75 f rt dh lo hi ind; omega
theorem uBCA75_dyn [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
    (rt : Joint S R) (dh : h.natDegree = 8192)
    (ind : u56 S.e (S.e * h + p) l) :
    1792 * R.card <= 6291456 + 277 * S.U.natDegree := by
  let c := S.U.natDegree / 256
  by_cases small : R.card <= 24 * c
  . unfold c at small; omega
  have top := f.top
  have h1 := interpG 8 8192 3 1 c (21 * c) 7 f rt dh (by decide) (by unfold c; omega) (by unfold c; omega)
    (by decide) (by decide) (by omega)
    (uBdg_G 8 8192 f rt c (21 * c) (by omega) (by unfold c; omega) (by unfold c; omega) ind)
  unfold c at h1; omega
theorem uBCA75_128 [PerfectRing F 2] {R : Finset F} (f : Frame S 128 16384 h l p)
    (rt : Joint S R) (dh : h.natDegree = 16384) (hi : S.U.natDegree <= 32768)
    (ind : u56_128 S.e (S.e * h + p) l) :
    896 * R.card <= 6291456 + 149 * S.U.natDegree := by
  let c := S.U.natDegree / 128
  by_cases small : R.card <= 24 * c
  . unfold c at small; omega
  have top := f.top
  have h1 := interpG 7 16384 3 1 c (21 * c) 7 f rt dh (by decide) (by unfold c; omega) (by unfold c; omega)
    (by decide) (by decide) (by omega)
    (uBdg_G 7 16384 f rt c (21 * c) (by omega) (by unfold c; omega) (by unfold c; omega) ind)
  unfold c at h1; omega
private abbrev Indep34G (q : ℕ) (e r L : F[X]) : Prop :=
  ∀ a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : F[X],
    a₀ ^ q * e ^ 2 + b₀ ^ q * r * e + c₀ ^ q * r ^ 2 +
    a₁ ^ q * L * e ^ 2 + b₁ ^ q * L * r * e + c₁ ^ q * L * r ^ 2 +
    a₂ ^ q * L ^ 2 * e ^ 2 + b₂ ^ q * L ^ 2 * r * e + c₂ ^ q * L ^ 2 * r ^ 2 +
    a₃ ^ q * L ^ 3 * e ^ 2 + b₃ ^ q * L ^ 3 * r * e + c₃ ^ q * L ^ 3 * r ^ 2 = 0 ->
    a₀ = 0 /\ b₀ = 0 /\ c₀ = 0 /\ a₁ = 0 /\ b₁ = 0 /\ c₁ = 0 /\
    a₂ = 0 /\ b₂ = 0 /\ c₂ = 0 /\ a₃ = 0 /\ b₃ = 0 /\ c₃ = 0
def Independent34 (e r L : F[X]) : Prop :=
  ∀ a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : F[X],
    a₀ ^ 256 * e ^ 2 + b₀ ^ 256 * r * e + c₀ ^ 256 * r ^ 2 +
    a₁ ^ 256 * L * e ^ 2 + b₁ ^ 256 * L * r * e + c₁ ^ 256 * L * r ^ 2 +
    a₂ ^ 256 * L ^ 2 * e ^ 2 + b₂ ^ 256 * L ^ 2 * r * e + c₂ ^ 256 * L ^ 2 * r ^ 2 +
    a₃ ^ 256 * L ^ 3 * e ^ 2 + b₃ ^ 256 * L ^ 3 * r * e + c₃ ^ 256 * L ^ 3 * r ^ 2 = 0 ->
    a₀ = 0 /\ b₀ = 0 /\ c₀ = 0 /\ a₁ = 0 /\ b₁ = 0 /\ c₁ = 0 /\
    a₂ = 0 /\ b₂ = 0 /\ c₂ = 0 /\ a₃ = 0 /\ b₃ = 0 /\ c₃ = 0
def Independent34_128 (e r L : F[X]) : Prop :=
  ∀ a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : F[X],
    a₀ ^ 128 * e ^ 2 + b₀ ^ 128 * r * e + c₀ ^ 128 * r ^ 2 +
    a₁ ^ 128 * L * e ^ 2 + b₁ ^ 128 * L * r * e + c₁ ^ 128 * L * r ^ 2 +
    a₂ ^ 128 * L ^ 2 * e ^ 2 + b₂ ^ 128 * L ^ 2 * r * e + c₂ ^ 128 * L ^ 2 * r ^ 2 +
    a₃ ^ 128 * L ^ 3 * e ^ 2 + b₃ ^ 128 * L ^ 3 * r * e + c₃ ^ 128 * L ^ 3 * r ^ 2 = 0 ->
    a₀ = 0 /\ b₀ = 0 /\ c₀ = 0 /\ a₁ = 0 /\ b₁ = 0 /\ c₁ = 0 /\
    a₂ = 0 /\ b₂ = 0 /\ c₂ = 0 /\ a₃ = 0 /\ b₃ = 0 /\ c₃ = 0
private def expand34 (e r L a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : F[X]) : F[X][X] :=
  C (e ^ 2) * here a₀ + C (r * e) * here b₀ + C (r ^ 2) * here c₀ +
  C (L * e ^ 2) * here a₁ + C (L * r * e) * here b₁ + C (L * r ^ 2) * here c₁ +
  C (L ^ 2 * e ^ 2) * here a₂ + C (L ^ 2 * r * e) * here b₂ + C (L ^ 2 * r ^ 2) * here c₂ +
  C (L ^ 3 * e ^ 2) * here a₃ + C (L ^ 3 * r * e) * here b₃ + C (L ^ 3 * r ^ 2) * here c₃
private theorem kill34_G (e : ℕ) [PerfectRing F 2] {ep r L : F[X]} (ind : Indep34G (2 ^ e) ep r L)
    (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : F[X])
    (van : (X + C X) ^ (2 ^ e) ∣ expand34 ep r L a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃) :
    a₀ = 0 /\ b₀ = 0 /\ c₀ = 0 /\ a₁ = 0 /\ b₁ = 0 /\ c₁ = 0 /\
    a₂ = 0 /\ b₂ = 0 /\ c₂ = 0 /\ a₃ = 0 /\ b₃ = 0 /\ c₃ = 0 := by
  have hq0 : (2 ^ e : ℕ) ≠ 0 := pow_ne_zero e (by decide)
  have pass (t : ℕ) :
      residue (2 ^ e) t a₀ = 0 /\ residue (2 ^ e) t b₀ = 0 /\ residue (2 ^ e) t c₀ = 0 /\
      residue (2 ^ e) t a₁ = 0 /\ residue (2 ^ e) t b₁ = 0 /\ residue (2 ^ e) t c₁ = 0 /\
      residue (2 ^ e) t a₂ = 0 /\ residue (2 ^ e) t b₂ = 0 /\ residue (2 ^ e) t c₂ = 0 /\
      residue (2 ^ e) t a₃ = 0 /\ residue (2 ^ e) t b₃ = 0 /\ residue (2 ^ e) t c₃ = 0 := by
    have z := uBCS_G e t van
    simp only [expand34, uAkl_G, eval_add, uBCR_G] at z
    obtain ⟨x0, hx0⟩ := uq5_G e t a₀; obtain ⟨y0, hy0⟩ := uq5_G e t b₀; obtain ⟨z0, hz0⟩ := uq5_G e t c₀
    obtain ⟨x1, hx1⟩ := uq5_G e t a₁; obtain ⟨y1, hy1⟩ := uq5_G e t b₁; obtain ⟨z1, hz1⟩ := uq5_G e t c₁
    obtain ⟨x2, hx2⟩ := uq5_G e t a₂; obtain ⟨y2, hy2⟩ := uq5_G e t b₂; obtain ⟨z2, hz2⟩ := uq5_G e t c₂
    obtain ⟨x3, hx3⟩ := uq5_G e t a₃; obtain ⟨y3, hy3⟩ := uq5_G e t b₃; obtain ⟨z3, hz3⟩ := uq5_G e t c₃
    rw [hx0, hy0, hz0, hx1, hy1, hz1, hx2, hy2, hz2, hx3, hy3, hz3] at z ⊢
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      ind x0 y0 z0 x1 y1 z1 x2 y2 z2 x3 y3 z3 (by
        apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R := F)))
        linear_combination z)
    simp [zero_pow hq0]
  have eq (v : F[X]) (z : ∀ t, residue (2 ^ e) t v = 0) : v = 0 := by
    ext n; simpa using congrArg (fun p : F[X] => p.coeff n) (z (n % 2 ^ e))
  exact ⟨eq a₀ (fun t => (pass t).1), eq b₀ (fun t => (pass t).2.1),
    eq c₀ (fun t => (pass t).2.2.1), eq a₁ (fun t => (pass t).2.2.2.1),
    eq b₁ (fun t => (pass t).2.2.2.2.1), eq c₁ (fun t => (pass t).2.2.2.2.2.1),
    eq a₂ (fun t => (pass t).2.2.2.2.2.2.1), eq b₂ (fun t => (pass t).2.2.2.2.2.2.2.1),
    eq c₂ (fun t => (pass t).2.2.2.2.2.2.2.2.1), eq a₃ (fun t => (pass t).2.2.2.2.2.2.2.2.2.1),
    eq b₃ (fun t => (pass t).2.2.2.2.2.2.2.2.2.2.1), eq c₃ (fun t => (pass t).2.2.2.2.2.2.2.2.2.2.2)⟩
private theorem ident34 {e : F[X]} (w : Fin 3 -> Fin 4 -> F[X]) (hh : AddPoly h) (ll : AddPoly l) :
    taylorAlgHom X (locG 2 3 w e p h l) =
    expand34 e (e * h + p) l
      (w 0 0 + w 1 0 * h + w 2 0 * h ^ 2 +
       (w 0 1 + w 1 1 * h + w 2 1 * h ^ 2) * l +
       (w 0 2 + w 1 2 * h + w 2 2 * h ^ 2) * l ^ 2 +
       (w 0 3 + w 1 3 * h + w 2 3 * h ^ 2) * l ^ 3)
      (w 1 0 + w 1 1 * l + w 1 2 * l ^ 2 + w 1 3 * l ^ 3)
      (w 2 0 + w 2 1 * l + w 2 2 * l ^ 2 + w 2 3 * l ^ 3)
      (w 0 1 + w 1 1 * h + w 2 1 * h ^ 2 + (w 0 3 + w 1 3 * h + w 2 3 * h ^ 2) * l ^ 2)
      (w 1 1 + w 1 3 * l ^ 2)
      (w 2 1 + w 2 3 * l ^ 2)
      (w 0 2 + w 1 2 * h + w 2 2 * h ^ 2 + (w 0 3 + w 1 3 * h + w 2 3 * h ^ 2) * l)
      (w 1 2 + w 1 3 * l)
      (w 2 2 + w 2 3 * l)
      (w 0 3 + w 1 3 * h + w 2 3 * h ^ 2)
      (w 1 3)
      (w 2 3) := by
  have ct (v : F[X]) : taylorAlgHom X (C v) = C v := taylor_C _ _
  have p3 (a b : F[X][X]) : (a + b) ^ 3 = a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 := by
    rw [pow_succ, add_pow_char _ _ 2]; ring
  simp only [locG, Nat.reduceAdd, map_sum, map_mul, map_add, map_pow, ct, undo, spread _ hh, spread _ ll,
    Fin.sum_univ_three, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 by decide, Nat.sub_zero,
    show (2 : ℕ) - 1 = 1 by decide, Nat.sub_self, pow_zero, pow_one, mul_one, p3]
  simp only [expand34, here, map_add, map_mul, map_pow, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, add_pow_char _ _ 2]
  ring_nf
  simp only [CharTwo.two_eq_zero, mul_zero, add_zero, zero_add]
private theorem clearGrid34_G (e D : ℕ) [PerfectRing F 2] {R : Finset F} (f : Frame S (2 ^ e) D h l p)
    (rt : Joint S R) (c k : ℕ) (big : k + 2 * c < R.card) (de : S.e.natDegree <= c) (dp : p.natDegree <= c)
    (ind : Indep34G (2 ^ e) S.e (S.e * h + p) l)
    (w : Fin 3 -> Fin 4 -> F[X]) (dw : ∀ i j, (w i j).natDegree <= k)
    (van : (∑ i, ∑ j, w i j * h ^ i.val * S.U ^ j.val * (S.e ^ (2 ^ e)) ^ (3 - j.val)) = 0) :
    ∀ i j, w i j = 0 := by
  have dv := allShift_G (2 ^ e) (locG 2 3 w S.e p h l) ((locG_deg dw de dp).trans_lt big)
    (fun x hx => locG_zero e D 2 3 f van x (rt _ hx))
  rw [ident34 w f.high f.low] at dv
  obtain ⟨a0, b0, c0, a1, b1, c1, a2, b2, c2, a3, b3, c3⟩ :=
    kill34_G e ind _ _ _ _ _ _ _ _ _ _ _ _ dv
  simp only [b3, c3, zero_mul, add_zero] at a3 a2 a1 a0 b2 c2 b1 c1 b0 c0
  simp only [a3, zero_mul, add_zero] at a2 a1 a0
  simp only [b2, c2, zero_mul, add_zero] at a2 a1 a0 b1 c1 b0 c0
  simp only [a2, zero_mul, add_zero] at a1 a0
  simp only [b1, c1, zero_mul, add_zero] at a1 a0 b0 c0
  simp only [a1, b0, c0, zero_mul, add_zero] at a0
  intro s t
  fin_cases s <;> fin_cases t <;>
    first | exact a0 | exact b0 | exact c0 | exact a1 | exact b1 | exact c1 |
            exact a2 | exact b2 | exact c2 | exact a3 | exact b3 | exact c3
theorem uBCD76_34 [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
    (rt : Joint S R) (dh : h.natDegree = 8192)
    (ind : Independent34 S.e (S.e * h + p) l) :
    1408 * R.card <= 2097152 + 395 * S.U.natDegree := by
  let c := S.U.natDegree / 256
  by_cases small : R.card <= 24 * c
  . unfold c at small; omega
  have top := f.top
  have h1 := interpG 8 8192 2 3 c (22 * c) 11 f rt dh (by decide) (by unfold c; omega) (by unfold c; omega)
    (by decide) (by decide) (by omega)
    (clearGrid34_G 8 8192 f rt c (22 * c) (by omega) (by unfold c; omega) (by unfold c; omega) ind)
  unfold c at h1; omega
theorem uBCD76_34_128 [PerfectRing F 2] {R : Finset F} (f : Frame S 128 16384 h l p)
    (rt : Joint S R) (dh : h.natDegree = 16384)
    (ind : Independent34_128 S.e (S.e * h + p) l) :
    704 * R.card <= 2097152 + 203 * S.U.natDegree := by
  let c := S.U.natDegree / 128
  by_cases small : R.card <= 24 * c
  . unfold c at small; omega
  have top := f.top
  have h1 := interpG 7 16384 2 3 c (22 * c) 11 f rt dh (by decide) (by unfold c; omega) (by unfold c; omega)
    (by decide) (by decide) (by omega)
    (clearGrid34_G 7 16384 f rt c (22 * c) (by omega) (by unfold c; omega) (by unfold c; omega) ind)
  unfold c at h1; omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.uvA
