import ProximityPrize.SubmissionBinaryLower.ExteriorWindowCuts63
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 6500
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Factor63
open Polynomial B6444Field B6407SeedResidue B6445Zero
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] {S : Source F} {P D : ℕ} {h l p : F[X]}

private theorem outer61 {m : ℕ} (hn : h ≠ 0) (v : Fin (m + 1) → F[X])
    (cap : ∀ i, (v i).natDegree < h.natDegree) (z : (∑ i, h ^ i.val * v i) = 0) :
    ∀ i, v i = 0 := by
  intro i
  by_contra hi
  have ne : (Finset.univ.filter (fun j => v j ≠ 0)).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨j, hj, mx⟩ := Finset.exists_max_image _ (fun t => t.val) ne
  have nz : v j ≠ 0 := (Finset.mem_filter.mp hj).2
  have dn := natDegree_mul (pow_ne_zero j.val hn) nz
  rw [natDegree_pow] at dn
  have e := congrArg (fun q : F[X] => q.coeff (h ^ j.val * v j).natDegree) z
  rw [finsetSum_coeff, coeff_zero, Finset.sum_eq_single j] at e
  · exact (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hn) nz)) (by
      rwa [coeff_natDegree] at e)
  · intro k _ kj
    by_cases zk : v k = 0
    · rw [zk, mul_zero, coeff_zero]
    have le := mx k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, zk⟩)
    have lt : k.val + 1 ≤ j.val := by have ne' : k.val ≠ j.val := fun t => kj (Fin.ext t); omega
    have t := Nat.mul_le_mul_right h.natDegree lt
    rw [add_mul, one_mul] at t
    apply coeff_eq_zero_of_natDegree_lt
    apply natDegree_mul_le.trans_lt
    rw [natDegree_pow, dn]
    have := cap k
    omega
  · simp

private theorem layer63 (f : Frame S P D h l p) (hd : h.natDegree = D)
    (m n k c r M : ℕ) (cc : max S.e.natDegree p.natDegree ≤ c)
    (dk : k < D) (separate : ∀ v:Fin (m+1) → F[X], (∀ i,(v i).natDegree ≤ k) →
      S.U ∣ (∑ i, h ^ i.val * v i) → (∑ i, h ^ i.val * v i) = 0)
    (pos : 0 < r) (low : r ≤ P) (high : m * D + n * S.U.natDegree + k < (M + 1) * r)
    (count : (m * c + k + 1) * r < (m + 1) * (n + 1) * (k + 1)) : Cut S M := by
  have hn : h ≠ 0 := by intro z; rw [z, natDegree_zero] at hd; omega
  obtain ⟨e0, e1⟩ := f.hiAxis61 hd (by omega) c cc
  obtain ⟨_, _, pu, pv⟩ := f.pack (le_refl _)
  have dv : (S.e ^ S.ℓ).natDegree ≤ S.U.natDegree := by rw [natDegree_pow, f.len, f.top]; omega
  let v := S.e ^ S.ℓ
  let B (z : Fin (n + 1) × Fin (m + 1) × Fin (k + 1)) : F[X] :=
    h ^ z.2.1.val * Polynomial.X ^ z.2.2.val * S.U ^ z.1.val * v ^ (n - z.1.val)
  have pk (z) : Packed S m (n * S.ℓ) (m * c + k) (B z) := by
    have p1 : Packed S m 0 (m * c) (h ^ z.2.1.val) := by
      have q := (e0.pow (m - z.2.1.val)).mul (e1.pow z.2.1.val)
      have hz : z.2.1.val ≤ m := by omega
      simp only [one_pow, one_mul, mul_one, mul_zero, zero_add] at q
      rw [← add_mul, Nat.sub_add_cancel hz] at q
      exact q
    have p2 : Packed S m 0 (m * c + k) (h ^ z.2.1.val * Polynomial.X ^ z.2.2.val) :=
      (p1.shift z.2.2.val).raise (by omega)
    have u := (p2.mul (pu.pow z.1.val)).mul (pv.pow (n - z.1.val))
    simp only [mul_zero, add_zero, zero_add] at u
    rw [← add_mul, Nat.add_sub_of_le (show z.1.val ≤ n by omega)] at u
    exact u
  have top (z) : (B z).natDegree ≤ m * D + n * S.U.natDegree + k := by
    apply natDegree_mul_le.trans
    apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
    rw [add_assoc]
    have d1 : (h ^ z.2.1.val * Polynomial.X ^ z.2.2.val).natDegree ≤ m * D + k := by
      apply natDegree_mul_le.trans
      rw [natDegree_pow, hd, natDegree_X_pow]
      exact Nat.add_le_add (Nat.mul_le_mul_right D (by omega)) (by omega)
    have d2 : (S.U ^ z.1.val).natDegree + (v ^ (n - z.1.val)).natDegree ≤ n * S.U.natDegree := by
      rw [natDegree_pow, natDegree_pow]
      apply le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ dv))
      rw [← add_mul, Nat.add_sub_of_le (show z.1.val ≤ n by omega)]
    omega
  have inj (w : Fin (n + 1) × Fin (m + 1) × Fin (k + 1) → F) (ne : w ≠ 0) :
      (∑ z, C (w z) * B z) ≠ 0 := by
    let rrow (j : Fin (n + 1)) (i : Fin (m + 1)) : F[X] := row (fun t => w (j, i, t))
    let W (j : Fin (n + 1)) : F[X] := ∑ i : Fin (m + 1), h ^ i.val * rrow j i
    have pass (j) (hdv:S.U ∣ W j) : W j = 0 :=
      separate (rrow j) (fun _ => row_deg _) hdv
    intro zero
    have rev : (∑ j : Fin (n + 1), W (Fin.rev j) * v ^ j.val * S.U ^ (n - j.val)) =
        ∑ j : Fin (n + 1), W j * S.U ^ j.val * v ^ (n - j.val) := by
      rw [← Equiv.sum_comp (Fin.revPerm)]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev, Nat.add_sub_add_right]
      have hj : j.val ≤ n := by omega
      rw [Nat.sub_sub_self hj]
      ring
    have eq0 : (∑ j : Fin (n + 1), W j * S.U ^ j.val * v ^ (n - j.val)) = 0 := by
      rw [← zero, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      unfold W
      rw [Finset.sum_mul, Finset.sum_mul, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      unfold rrow row
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      unfold B
      ring
    rw [← rev] at eq0
    have zrev := Pole53.layers f.un f.redU n (fun j => W (Fin.rev j))
      (fun j => pass (Fin.rev j)) eq0
    have zW : ∀ j, W j = 0 := fun j => by simpa [Fin.rev_rev] using zrev (Fin.rev j)
    apply ne
    funext ⟨j, i, t⟩
    have zi := outer61 hn (rrow j) (fun a => (row_deg _).trans_lt (by rwa [hd])) (zW j) i
    exact row_zero _ zi t
  have nc : (m * c + k + 1) * r < Fintype.card (Fin (n + 1) × Fin (m + 1) × Fin (k + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have := count
    nlinarith
  obtain ⟨g, gn, dg, w⟩ := interpolateWith S B m (n * S.ℓ) (m * c + k) r _ pk top inj
    (by rwa [f.len]) nc
  exact ⟨r, pos, g, gn, dg.trans_lt high, w⟩


variable [CharP F 2] (η:BF64 →+* F)
local notation "Hi" => (linear η high6)
local notation "Lo" => (linear η low6)
attribute [local irreducible] linear

private theorem mix61 (f : Frame S 256 8192 Hi Lo p)
    (de : S.e.natDegree ≤ 61) (dp : p.natDegree ≤ 61) (lo : 9984 ≤ S.U.natDegree)
    (no : ¬ Cut S ((16384 + S.U.natDegree + 610) / 5))
    {B2 B1 B0 W : F[X]} (dB2 : B2.natDegree ≤ 670) (dB1 : B1.natDegree ≤ 670) (dB0 : B0.natDegree ≤ 670)
    (e2 : B2 * Hi ^ 2 + B1 * Hi + B0 = W * S.U) :
    B2 * p ^ 2 + B1 * S.e * p + B0 * S.e ^ 2 = 0 := by
  by_contra n
  apply no
  refine ⟨1, by decide, B2 * p ^ 2 + B1 * S.e * p + B0 * S.e ^ 2, n, ?_, ?_⟩
  · apply (natDegree_add_le _ _).trans_lt
    refine max_lt ((natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)) ?_
    · exact natDegree_mul_le.trans_lt (by rw [natDegree_pow]; omega)
    · exact natDegree_mul_le.trans_lt (Nat.add_le_add natDegree_mul_le le_rfl |>.trans_lt (by omega))
    · exact natDegree_mul_le.trans_lt (by rw [natDegree_pow]; omega)
  · intro R _ _ σ x y nil hJ hU he
    rw [pow_one] at nil
    have h2F : (2 : F[X]) = 0 := CharTwo.two_eq_zero
    have z : B2 * p ^ 2 + B1 * S.e * p + B0 * S.e ^ 2 =
        S.J * (B2 * S.J + B1 * S.e) + W * S.e ^ 2 * S.U := by
      rw [f.ej]
      linear_combination S.e ^ 2 * e2 - (B2 * Hi * S.e * p + B2 * Hi ^ 2 * S.e ^ 2 + B1 * Hi * S.e ^ 2) * h2F
    rw [nil, add_zero, z, map_add, map_mul, map_mul]
    have hv : (eval₂RingHom σ x) S.J = 0 := hJ
    have hu : (eval₂RingHom σ x) S.U = 0 := hU
    rw [hv, hu, zero_mul, mul_zero, add_zero]

private theorem narrow61 [PerfectRing F 2] (f : Frame S 256 8192 Hi Lo p)
    (lo : 9984 ≤ S.U.natDegree) (de : S.e.natDegree ≤ 61) (dp : p.natDegree ≤ 61)
    (no : ¬ Cut S ((16384 + S.U.natDegree + 610) / 5))
    {A2 A1 A0 B2 B1 B0 : F[X]}
    (dA2 : A2.natDegree ≤ 670) (dA1 : A1.natDegree ≤ 670) (dA0 : A0.natDegree ≤ 670)
    (dB2 : B2.natDegree ≤ 670) (dB1 : B1.natDegree ≤ 670) (dB0 : B0.natDegree ≤ 670)
    (eq : (A2 * Hi ^ 2 + A1 * Hi + A0) * S.U = (B2 * Hi ^ 2 + B1 * Hi + B0) * S.e ^ S.ℓ) :
    A2 = 0 ∧ A1 = 0 ∧ A0 = 0 ∧ B2 = 0 ∧ B1 = 0 ∧ B0 = 0 := by
  have ex : S.e ^ S.ℓ ∣ A2 * Hi ^ 2 + A1 * Hi + A0 :=
    f.redU.symm.dvd_of_dvd_mul_right ⟨B2 * Hi ^ 2 + B1 * Hi + B0, by rw [eq, mul_comm]⟩
  obtain ⟨W, hw⟩ := ex
  rw [mul_comm (S.e ^ S.ℓ)] at hw
  have hx : B2 * Hi ^ 2 + B1 * Hi + B0 = W * S.U := by
    apply mul_right_cancel₀ (pow_ne_zero S.ℓ f.en)
    rw [← eq, hw]; ring
  have dh : (Hi).natDegree = 8192 := linear_degree η high6 13 (by decide) (by decide +kernel)
  have nh : Hi ≠ 0 := by intro z; rw [z, natDegree_zero] at dh; omega
  by_cases wn : W = 0
  · have low (a2 a1 a0 : F[X]) (d2 : a2.natDegree ≤ 670) (d1 : a1.natDegree ≤ 670) (d0 : a0.natDegree ≤ 670)
        (he : a2 * Hi ^ 2 + a1 * Hi + a0 = 0) : a2 = 0 ∧ a1 = 0 ∧ a0 = 0 := by
      have ha2 : a2 = 0 := by
        by_contra nz
        have top : 16384 ≤ (a2 * Hi ^ 2).natDegree := by
          rw [natDegree_mul nz (pow_ne_zero 2 nh), natDegree_pow, dh]; omega
        have rest : (a1 * Hi + a0).natDegree ≤ 8862 :=
          (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
        have hlt : (a1 * Hi + a0).natDegree < (a2 * Hi ^ 2).natDegree := by omega
        have d' := natDegree_add_eq_left_of_natDegree_lt hlt
        rw [show a2 * Hi ^ 2 + (a1 * Hi + a0) = 0 by linear_combination he, natDegree_zero] at d'
        omega
      rw [ha2, zero_mul, zero_add] at he
      have ha1 : a1 = 0 := by
        by_contra nz
        have hlt : a0.natDegree < (a1 * Hi).natDegree := by rw [natDegree_mul nz nh, dh]; omega
        have d' := natDegree_add_eq_left_of_natDegree_lt hlt
        rw [he, natDegree_zero, natDegree_mul nz nh, dh] at d'
        omega
      rw [ha1, zero_mul, zero_add] at he
      exact ⟨ha2, ha1, he⟩
    rw [wn, zero_mul] at hw hx
    obtain ⟨a2, a1, a0⟩ := low A2 A1 A0 dA2 dA1 dA0 hw
    obtain ⟨b2, b1, b0⟩ := low B2 B1 B0 dB2 dB1 dB0 hx
    exact ⟨a2, a1, a0, b2, b1, b0⟩
  rw [f.len] at hw
  exact False.elim (Narrow61.projected61 η dA2 dA1 dA0 dB2 dB1 dB0 lo wn f.en hw hx
    (by rw [f.eu, f.len]) (mix61 η f de dp lo no dB2 dB1 dB0 hx))

theorem price_edge63 [PerfectRing F 2] (f : Frame S 256 8192 Hi Lo p)
    (lo : 9984 ≤ S.U.natDegree) (hi : S.U.natDegree ≤ 15616) :
    Cut S ((16384 + S.U.natDegree + 610) / 5) := by
  have t := f.top
  have de : S.e.natDegree ≤ 61 := by omega
  have dp : p.natDegree ≤ 61 := by omega
  have dh : (Hi).natDegree = 8192 := linear_degree η high6 13 (by decide) (by decide +kernel)
  have ax := f.hiAxis61 dh (by decide) 61 (by omega)
  by_contra no
  obtain ⟨_, _, pu, pv⟩ := f.pack le_rfl
  let B (z : Fin 3 × Bool × Fin 611) : F[X] :=
    Hi ^ z.1.val * pick S.U (S.e ^ S.ℓ) z.2.1 * Polynomial.X ^ z.2.2.val
  have pk (z) : Packed S 2 S.ℓ (2 * 61 + 610) (B z) := by
    have p1 : Packed S 2 0 (2 * 61) (Hi ^ z.1.val) := by
      have q := (ax.1.pow (2 - z.1.val)).mul (ax.2.pow z.1.val)
      have hz : z.1.val ≤ 2 := by omega
      rw [one_pow, one_mul, mul_one, mul_one, mul_zero, mul_zero, zero_add,
        ← add_mul, Nat.sub_add_cancel hz] at q
      exact q
    have b : Packed S 0 S.ℓ 0 (pick S.U (S.e ^ S.ℓ) z.2.1) := by unfold pick; split; exact pu; exact pv
    simpa [B] using ((p1.mul b).shift z.2.2.val).raise (by omega)
  have top (z) : (B z).natDegree ≤ 16384 + S.U.natDegree + 610 := by
    apply natDegree_mul_le.trans
    apply Nat.add_le_add
    · apply natDegree_mul_le.trans
      refine Nat.add_le_add ?_ ?_
      · rw [natDegree_pow, dh]; have := z.1.isLt; omega
      · unfold pick; split
        · exact le_rfl
        · rw [natDegree_pow, f.len]; omega
    · rw [natDegree_X_pow]; have := z.2.2.isLt; omega
  have ind (w : Fin 3 × Bool × Fin 611 → F) (hn : w ≠ 0) : (∑ z, C (w z) * B z) ≠ 0 := by
    let r (i : Fin 3) (j : Bool) : F[X] := row (fun t => w (i, j, t))
    have eq : (∑ z, C (w z) * B z) =
        (r 2 true * Hi ^ 2 + r 1 true * Hi + r 0 true) * S.U +
        (r 2 false * Hi ^ 2 + r 1 false * Hi + r 0 false) * S.e ^ S.ℓ := by
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three, Fintype.sum_prod_type, Fintype.sum_bool]
      have mk (i : Fin 3) (j : Bool) :
          (∑ t : Fin 611, C (w (i, j, t)) * B (i, j, t)) =
            r i j * Hi ^ i.val * pick S.U (S.e ^ S.ℓ) j := by
        unfold r row
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        unfold B; ring
      simp only [mk, pick, ite_true, Bool.false_eq_true, ite_false,
        Fin.val_zero, Fin.val_one, Fin.val_two]
      ring
    intro z
    rw [eq] at z
    have rd0 (i : Fin 3) (j : Bool) : (r i j).natDegree ≤ 610 := row_deg _
    have rd (i : Fin 3) (j : Bool) : (r i j).natDegree ≤ 670 := (rd0 i j).trans (by decide)
    have h2F : (2 : F[X]) = 0 := CharTwo.two_eq_zero
    obtain ⟨a2, a1, a0, b2, b1, b0⟩ := narrow61 η f lo de dp no
      (rd 2 true) (rd 1 true) (rd 0 true) (rd 2 false) (rd 1 false) (rd 0 false)
      (by linear_combination z - ((r 2 false * Hi ^ 2 + r 1 false * Hi + r 0 false) * S.e ^ S.ℓ) * h2F)
    have zr : ∀ (i : Fin 3) (j : Bool), r i j = 0 := by
      intro i j
      fin_cases i <;> cases j
      · exact b0
      · exact a0
      · exact b1
      · exact a1
      · exact b2
      · exact a2
    apply hn
    funext ⟨i, j, t⟩
    exact row_zero _ (zr i j) t
  have count : (2 * 61 + 610 + 1) * 5 < Fintype.card (Fin 3 × Bool × Fin 611) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    decide
  obtain ⟨q, hq, dq, cut⟩ := interpolateWith S B 2 S.ℓ (2 * 61 + 610) 5 _ pk top ind
    (by rw [f.len]; decide) count
  exact no ⟨5, by decide, q, hq, by omega, cut⟩

def width (u:ℕ):ℕ:=min 1135 (min (u/15) (920+8*(u-15616)))

def Obstruction (S:Source F) (h:F[X]):Prop:=
 ∃ A B C:F[X], A.natDegree≤width S.U.natDegree ∧ B.natDegree≤width S.U.natDegree ∧
   C.natDegree≤width S.U.natDegree ∧ S.U ∣ A*h^2+B*h+C ∧ A*h^2+B*h+C ≠ 0

theorem quadratic (f:Frame S 256 8192 Hi Lo p) {R:Finset F} (rt:Joint S R)
    (lo:3840≤S.U.natDegree) (hi:S.U.natDegree≤17920)
    (expensive:2090+S.U.natDegree<3*R.card):
    Obstruction S Hi:=by
  have top:=f.top
  have hd:(Hi).natDegree=8192:=linear_degree η high6 13 (by decide) (by decide +kernel)
  by_contra none
  have sep (k:ℕ) (bound:k≤min 1135 (min (S.U.natDegree/15) (920+8*(S.U.natDegree-15616)))) (v:Fin (2+1) → F[X])
      (dv:∀ i,(v i).natDegree≤k) (dvU:S.U ∣ (∑ i, (Hi) ^ i.val * v i)) :
       (∑ i, (Hi) ^ i.val * v i)=0:=by
    have eq:(∑ i:Fin (2+1),(Hi)^i.val*v i)=v 2*Hi^2+v 1*Hi+v 0:=by
      rw[Fin.sum_univ_three]
      simp only[Fin.val_zero,Fin.val_one,Fin.val_two,pow_zero,pow_one]
      ring
    by_contra ne
    rw[eq] at dvU ne
    exact none ⟨v 2,v 1,v 0,(dv 2).trans bound,(dv 1).trans bound,(dv 0).trans bound,dvU,ne⟩
  by_cases le7680:S.U.natDegree≤7680
  · have cut:=layer63 f hd 2 100 233 30 241 ((16617+100*S.U.natDegree)/241)
      (by omega) (by decide) (sep _ (by omega)) (by decide) (by decide) (by omega) (by decide)
    have cr:=cut_card cut rt
    omega
  by_cases le11136:S.U.natDegree≤11136
  · have cut:=layer63 f hd 2 99 474 43 254 ((16858+99*S.U.natDegree)/254)
      (by omega) (by decide) (sep _ (by omega)) (by decide) (by decide) (by omega) (by decide)
    have cr:=cut_card cut rt
    omega
  by_cases le13440:S.U.natDegree≤13440
  · have cut:=layer63 f hd 2 90 684 52 237 ((17068+90*S.U.natDegree)/237)
      (by omega) (by decide) (sep _ (by omega)) (by decide) (by decide) (by omega) (by decide)
    have cr:=cut_card cut rt
    omega
  by_cases le14848:S.U.natDegree≤14848
  · have cut:=layer63 f hd 2 92 835 58 245 ((17219+92*S.U.natDegree)/245)
      (by omega) (by decide) (sep _ (by omega)) (by decide) (by decide) (by omega) (by decide)
    have cr:=cut_card cut rt
    omega
  by_cases le15616:S.U.natDegree≤15616
  · have cut:=layer63 f hd 2 93 920 61 249 ((17304+93*S.U.natDegree)/249)
      (by omega) (by decide) (sep _ (by omega)) (by decide) (by decide) (by omega) (by decide)
    have cr:=cut_card cut rt
    omega
  by_cases le15744:S.U.natDegree≤15744
  · have cut:=layer63 f hd 2 88 928 61 236 ((17312+88*S.U.natDegree)/236)
      (by omega) (by decide) (sep _ (by omega)) (by decide) (by decide) (by omega) (by decide)
    have cr:=cut_card cut rt
    omega
  by_cases le16512:S.U.natDegree≤16512
  · have cut:=layer63 f hd 2 38 1024 64 104 ((17408+38*S.U.natDegree)/104)
      (by omega) (by decide) (sep _ (by omega)) (by decide) (by decide) (by omega) (by decide)
    have cr:=cut_card cut rt
    omega
  by_cases le17024:S.U.natDegree≤17024
  · have cut:=layer63 f hd 2 48 1080 66 131 ((17464+48*S.U.natDegree)/131)
      (by omega) (by decide) (sep _ (by omega)) (by decide) (by decide) (by omega) (by decide)
    have cr:=cut_card cut rt
    omega
  by_cases le17408:S.U.natDegree≤17408
  · have cut:=layer63 f hd 2 80 1135 68 217 ((17519+80*S.U.natDegree)/217)
      (by omega) (by decide) (sep _ (by omega)) (by decide) (by decide) (by omega) (by decide)
    have cr:=cut_card cut rt
    omega
  by_cases le17536:S.U.natDegree≤17536
  · have cut:=f.rectHiInner61 hd 2 71 1141 68 193 ((17525+71*S.U.natDegree)/193)
      (by omega) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
    have cr:=cut_card cut rt
    omega
  by_cases le17664:S.U.natDegree≤17664
  · have cut:=f.rectHiInner61 hd 2 21 1163 69 59 ((17547+21*S.U.natDegree)/59)
      (by omega) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
    have cr:=cut_card cut rt
    omega
  by_cases le17920:S.U.natDegree≤17920
  · have cut:=f.rectHiInner61 hd 2 18 1190 70 51 ((17574+18*S.U.natDegree)/51)
      (by omega) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
    have cr:=cut_card cut rt
    omega
  omega

private theorem clear_equation (f:Frame S 256 8192 Hi Lo p) {R:Finset F}
    (rt:Joint S R) (lo:3840≤S.U.natDegree) (hi:S.U.natDegree≤17920)
    (expensive:2090+S.U.natDegree<3*R.card) {A B C:F[X]}
    (da:A.natDegree≤width S.U.natDegree) (db:B.natDegree≤width S.U.natDegree)
    (dc:C.natDegree≤width S.U.natDegree) (dvd:S.U ∣ A*Hi^2+B*Hi+C):
    A*p^2-B*p*S.e+C*S.e^2=0:=by
  apply vanish_on _ R
  · have top:=f.top
    have ak:=natDegree_mul_le (p:=A) (q:=p^2)
    have bk:=natDegree_mul_le (p:=B) (q:=p)
    have ck:=natDegree_mul_le (p:=C) (q:=S.e^2)
    have bk':=natDegree_mul_le (p:=B*p) (q:=S.e)
    rw[natDegree_pow] at ak ck
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    have low:=natDegree_sub_le (A*p^2) (B*p*S.e)
    unfold width at da db dc
    omega
  intro x hx
  obtain ⟨J,U,_⟩:=rt x hx
  have z:(A*Hi^2+B*Hi+C).eval x=0:=by
    obtain ⟨v,e⟩:=dvd
    rw[e,eval_mul,U,zero_mul]
  rw[f.ej,eval_add,eval_mul] at J
  simp only[eval_add,eval_mul,eval_pow] at z
  simp only[eval_add,eval_sub,eval_pow,eval_mul]
  linear_combination (S.e.eval x)^2*z+
    (A.eval x*(p.eval x-(Hi).eval x*S.e.eval x)-B.eval x*S.e.eval x)*J

private theorem factor {e p h A B C:F[X]} (cop:IsCoprime p e) (en:e≠0)
    (z:A*p^2-B*p*e+C*e^2=0) {k:ℕ}
    (da:A.natDegree≤k) (db:B.natDegree≤k) (dc:C.natDegree≤k):
    ∃ a b:F[X],a.natDegree≤k ∧ b.natDegree≤k ∧ (a≠0 → a.natDegree+e.natDegree≤k) ∧
      A*h^2+B*h+C=(h*e+p)*(a*h+b):=by
  have step (u v:F[X]) (hz:u*p+v*e=0):e ∣ u:=by
    obtain ⟨x,y,hxy⟩:=cop
    refine ⟨u*y-x*v,?_⟩
    linear_combination x*hz-u*hxy
  obtain ⟨w,hw⟩:=step (A*p) (C*e-B*p) (by linear_combination z)
  obtain ⟨a,ha⟩:=step A (-w) (by linear_combination hw)
  rw[ha] at z
  have zero:(B-a*p)*p+(-C)*e=0:=by
    apply mul_left_cancel₀ en
    rw[mul_zero]
    linear_combination -z
  obtain ⟨b,hb⟩:=step (B-a*p) (-C) zero
  rw[hb] at zero
  have hc:C=b*p:=by
    apply mul_left_cancel₀ en
    linear_combination -zero
  refine ⟨a,b,?_,?_,?_,?_⟩
  · by_cases az:a=0
    · simp[az]
    rw[ha,natDegree_mul en az] at da
    omega
  · by_cases bz:b=0
    · simp[bz]
    by_cases pn:p=0
    · rw[pn,mul_zero,sub_zero] at hb
      rw[hb,natDegree_mul en bz] at db
      omega
    rw[hc,natDegree_mul bz pn] at dc
    omega
  · intro an
    rw[ha,natDegree_mul en an] at da
    omega
  rw[ha,hc]
  linear_combination h*hb

def Short (S:Source F) (h p:F[X]):Prop:=
 ∃ a b:F[X], a≠0 ∧ max a.natDegree b.natDegree≤width S.U.natDegree ∧
   a*p≠b*S.e ∧ S.U ∣ S.J*(a*h+b) ∧ (S.U.natDegree=15616 → S.e.natDegree<29)

theorem short_complement [IsAlgClosed F] (f:Frame S 256 8192 Hi Lo p)
    {R:Finset F} (rt:Joint S R) (lo:3840≤S.U.natDegree) (hi:S.U.natDegree≤17920)
    (expensive:2090+S.U.natDegree<3*R.card):
    S.U.natDegree≤15744 ∧ Short S Hi p:=by
  obtain ⟨A,B,C,da,db,dc,dvd,nz⟩:=quadratic η f rt lo hi expensive
  have y:=clear_equation η f rt lo hi expensive da db dc dvd
  have cop:IsCoprime p S.e:=by
    obtain ⟨u,v,eq⟩:=f.red
    rw[f.ej] at eq
    refine ⟨u,u*Hi+v,?_⟩
    linear_combination eq
  obtain ⟨a,b,ac,bc,capA,eq⟩:=factor (h:=Hi) cop f.en y da db dc
  rw[←f.ej] at eq
  rw[eq] at dvd nz
  have mass (w:F[X]) (wn:w≠0) (d:S.U ∣ S.J^2*w):
      2*S.U.natDegree≤4550+3*w.natDegree ∧
      (9984≤S.U.natDegree → S.U.natDegree≤17152 → 4*S.U.natDegree≤17054+5*w.natDegree) ∧
      (S.U.natDegree=15616 → 9094≤w.natDegree):=by
    let T:=S.U.roots.toFinset
    have nt:T.card=S.U.natDegree:=by
      rw[show T=S.U.roots.toFinset from rfl,Multiset.toFinset_card_of_nodup
        (nodup_roots (Narrow62.sep62 η f)),IsAlgClosed.card_roots_eq_natDegree]
    have good:Joint S (T \ w.roots.toFinset):=by
      intro x hx
      obtain ⟨xT,xw⟩:=Finset.mem_sdiff.mp hx
      have vx:S.U.eval x=0:=(mem_roots f.un).mp (Multiset.mem_toFinset.mp xT)
      have wx:w.eval x≠0:=fun h=>xw (Multiset.mem_toFinset.mpr ((mem_roots wn).mpr h))
      have px:(S.J^2*w).eval x=0:=by
        obtain ⟨q,dq⟩:=d
        rw[dq,eval_mul,vx,zero_mul]
      rw[eval_mul,eval_pow] at px
      refine ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.mp px).resolve_right wx),vx,?_⟩
      intro h
      obtain ⟨c,d,cd⟩:=f.redU
      have e0:=congrArg (eval x) cd
      rw[f.len,eval_add,eval_mul,eval_mul,vx,eval_pow,h,zero_pow (by decide),mul_zero,mul_zero,zero_add,eval_one] at e0
      exact zero_ne_one e0
    have c:=Narrow62.finish_joint62 η f good
    have b:T.card≤(T \ w.roots.toFinset).card+w.roots.toFinset.card:=Finset.card_le_card_sdiff_add_card
    have d:=w.roots.toFinset_card_le.trans (card_roots' w)
    refine ⟨by omega,?_,?_⟩
    · intro low high
      have strong:=cut_card (Narrow61.price61 η f low high) good
      omega
    intro edge
    have strong:=cut_card (price_edge63 η f (by omega) (by omega)) good
    omega
  have forced (w:F[X]) (wn:w≠0) (wc:w.natDegree≤width S.U.natDegree)
      (d:S.U ∣ S.J^2*w):False:=by
    have size:=(mass w wn d).1
    unfold width at wc
    omega
  have an:a≠0:=by
    intro az
    rw[az,zero_mul,zero_add] at dvd nz
    have bn:b≠0:=(mul_ne_zero_iff.mp nz).2
    apply forced b bn bc
    rw[pow_two,mul_assoc]
    exact dvd_mul_of_dvd_right dvd _
  constructor
  · have sz:=mass (a*Hi+b) (mul_ne_zero_iff.mp nz).2 (by
      rw[pow_two,mul_assoc]
      exact dvd_mul_of_dvd_right dvd _)
    have dh:(Hi).natDegree=8192:=linear_degree η high6 13 (by decide) (by decide +kernel)
    have d1:=natDegree_mul_le (p:=a) (q:=Hi)
    have d2:=natDegree_add_le (a*Hi) b
    have top:=f.top
    unfold width at ac bc
    have weak:=sz.1
    by_cases low:S.U.natDegree<9984
    · omega
    have strong:=sz.2.1 (by omega) (by omega)
    omega
  have drop:S.U.natDegree=15616 → S.e.natDegree<29:=by
    intro edge
    have hint:=(mass (a*Hi+b) (mul_ne_zero_iff.mp nz).2 (by
      rw[pow_two,mul_assoc]
      exact dvd_mul_of_dvd_right dvd _)).2.2 edge
    have boundA:=capA an
    have dh:(Hi).natDegree=8192:=linear_degree η high6 13 (by decide) (by decide +kernel)
    have d1:=natDegree_mul_le (p:=a) (q:=Hi)
    have d2:=natDegree_add_le (a*Hi) b
    unfold width at boundA bc
    omega
  refine ⟨a,b,an,max_le ac bc,?_,dvd,drop⟩
  intro same
  have id:(a*Hi+b)*S.e=S.J*a:=by
    rw[f.ej]
    linear_combination -same
  apply forced a an ac
  rw[pow_two,mul_assoc,←id,←mul_assoc]
  exact dvd_mul_of_dvd_left dvd _

def JointComplement (R:Finset F):Prop:=
 ∃ (η:BF64 →+* F) (S:Source F) (p:F[X]), Split60 S η p ∧ Joint S R ∧
   3840≤S.U.natDegree ∧ S.U.natDegree≤15744 ∧
   2090+S.U.natDegree<3*R.card ∧ 3*R.card≤4550+S.U.natDegree ∧
   Short S (linear η high6) p

theorem window_complement [IsAlgClosed F] {B J D:F[X]} {R:Finset F} {m ex v off h:ℕ}
    (w:JetWindow63 B J D R m ex v off h):
    JointComplement R ∧ R.card≤6559 ∧ m≤8711:=by
  obtain ⟨_,_,sub,η,S,p,g,f,_,_,_,dy,_,joint,_,miss,high,u,_,lb,ub,ep⟩:=w
  have hu:3840≤S.U.natDegree:=by
    by_contra! small
    have price:=Exterior63.low_price63 η f joint (by omega) small ep
    omega
  have hd:S.U.natDegree≤17920:=by
    by_contra! big
    have price:=Exterior63.high_price63 η f joint big ub
    omega
  have need:2090+S.U.natDegree<3*R.card:=by omega
  obtain ⟨hi,short⟩:=short_complement η f joint hu hd need
  have upper:4*R.card≤S.U.natDegree+10802 ∧ R.card≤6559:=by
    by_cases large:9984≤S.U.natDegree
    · have better:=cut_card (Narrow61.price61 η f large (by omega)) joint
      omega
    omega
  exact ⟨⟨η,S,p,f,joint,hu,hi,need,high,short⟩,upper.2,by omega⟩
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Factor63
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407Table4Common B6407NativePlace B6407ScaledShearPullback B6407SmallGateOrdinary
open B6407GradedShear B6407HomogeneousShear
open B6407MixedTotal (three regular)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open B6407TerminalResultant (planeMap planeValue)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
open B6443Zero
open B6444Jet.Factor63 (JointComplement window_complement)
def NativeComplement63 (D:KerD45Data):Prop:=
 ∃ H:(AlgebraicClosure K)[X],H≠0 ∧ z43_rhs D=z43_lhs D*H ∧
    H.natDegree≤8*(D.W_F-5242874)+12*D.n0+7*D.n1-2097176 ∧
    JointComplement ((z43_sites D 1).filter (fun x=>H.rootMultiplicity x=0))
theorem payment_or_complement63 (price:B6445Zero.JointPrice62 (AlgebraicClosure K)) (hq:q=1∨q=2) (window:ResidualWindow f)
  (geom:Geometry f) (derivativeGate:B6407SmallGateOrdinary.DerivativeGate f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤501248)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<72501)
  (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (clean:MiddleStable f z)
  (R T:E) (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
    (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q) ∨
  (1000000<S.card ∧ NativeResidual63 d.D ∧ 1977≤(nativeFiniteOneSites d.D).card ∧
   1977≤d.D.n1 ∧ d.D.n1≤8711 ∧ 3840≤d.D.n1+(8*(d.D.W_F-5242874)+12*d.D.n0+7*d.D.n1-2097176) ∧
   NativeComplement63 d.D):=by
 rcases payment_or_counts63 price hq window geom derivativeGate plane native gap
    hz d low s mid clean R T normal den red stable with pay|⟨many,win,fin,first,_,room⟩
 ·exact Or.inl pay
 refine Or.inr ⟨many,win,fin,first,?_⟩
 obtain ⟨_,outside,_,⟨H,hn,eq,dh,jet⟩,_⟩:=win
 obtain ⟨comp,_,size⟩:=window_complement jet
 exact ⟨size,room,H,hn,eq,dh,comp⟩

theorem payment_given_complement63 (price:B6445Zero.JointPrice62 (AlgebraicClosure K)) (hq:q=1∨q=2) (window:ResidualWindow f)
  (geom:Geometry f) (derivativeGate:B6407SmallGateOrdinary.DerivativeGate f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤501248)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<72501)
  (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (clean:MiddleStable f z)
  (R T:E) (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
    (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (closed:1000000<S.card → NativeResidual63 d.D → 1977≤(nativeFiniteOneSites d.D).card →
    1977≤d.D.n1 → d.D.n1≤8711 → 3840≤d.D.n1+(8*(d.D.W_F-5242874)+12*d.D.n0+7*d.D.n1-2097176) →
    ¬NativeComplement63 d.D):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 rcases payment_or_complement63 price hq window geom derivativeGate plane native gap
   hz d low s mid clean R T normal den red stable with pay|⟨many,win,fin,first,last,room,comp⟩
 ·exact pay
 exact (closed many win fin first last room comp).elim
end
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
