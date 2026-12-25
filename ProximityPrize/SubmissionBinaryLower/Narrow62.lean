import ProximityPrize.SubmissionBinaryLower.Narrow62Sixteen
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6444Field B6407SeedResidue
open scoped BigOperators Classical
noncomputable section
namespace Narrow62
variable {F : Type} [Field F]

section StratumAndPrice62
variable [CharP F 2]

variable {S : Source F} {p : F[X]} (η : BF64 →+* F)
local notation "Hi" => linear η high6
local notation "Lo" => linear η low6
attribute [local irreducible] linear

theorem dualLayers1 (f : Frame S 256 8192 Hi Lo p)
    (k c n r M : ℕ)
    (cc : max S.e.natDegree p.natDegree ≤ c)
    (pos : 0 < r) (low : r ≤ 256)
    (high : k + 8192 + n * S.U.natDegree < (M + 1) * r)
    (count : (c + k + 1) * r < (n + 1) * (2 * (k + 1)))
    (pass : ∀ A1 A0 : F[X], A1.natDegree ≤ k → A0.natDegree ≤ k →
      S.U ∣ A1 * Hi + A0 → A1 = 0 ∧ A0 = 0) : Cut S M := by
  have dh : (Hi).natDegree = 8192 := linear_degree η high6 13 (by decide) (by decide +kernel)
  obtain ⟨e0,e1⟩:=f.hiAxis61 dh (by decide) c cc
  obtain ⟨_, _, pu, pv⟩ := f.pack (le_refl _)
  have dv : (S.e ^ S.ℓ).natDegree ≤ S.U.natDegree := by rw [natDegree_pow, f.len, f.top]; omega
  let u := S.e ^ S.ℓ
  let B (z : Fin (n + 1) × Fin 2 × Fin (k + 1)) : F[X] :=
    Hi ^ z.2.1.val * Polynomial.X ^ z.2.2.val * u ^ z.1.val * S.U ^ (n - z.1.val)
  have pk (z : Fin (n + 1) × Fin 2 × Fin (k + 1)) : Packed S 1 (n * S.ℓ) (c + k) (B z) := by
    have p1 : Packed S 1 0 c (Hi ^ z.2.1.val) := by
      have hz : z.2.1.val = 0 ∨ z.2.1.val = 1 := by omega
      rcases hz with h0 | h1
      · rw [h0, pow_zero]; exact e0
      · rw [h1, pow_one]; exact e1
    have p2 : Packed S 1 0 (c + k) (Hi ^ z.2.1.val * Polynomial.X ^ z.2.2.val) :=
      (p1.shift z.2.2.val).raise (by have := z.2.2.isLt; omega)
    have q := (p2.mul (pv.pow z.1.val)).mul (pu.pow (n - z.1.val))
    simp only [mul_zero, add_zero, zero_add] at q
    rw [← add_mul, Nat.add_sub_of_le (show z.1.val ≤ n by omega)] at q
    exact q
  have top (z : Fin (n + 1) × Fin 2 × Fin (k + 1)) : (B z).natDegree ≤ k + 8192 + n * S.U.natDegree := by
    have d1 : z.2.1.val ≤ 1 := by omega
    have d2 : z.2.2.val ≤ k := by have := z.2.2.isLt; omega
    apply natDegree_mul_le.trans
    apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
    rw [add_assoc]
    refine Nat.add_le_add ?_ ?_
    · apply natDegree_mul_le.trans
      rw [natDegree_pow, dh, natDegree_X_pow]
      omega
    · have h1 : (u ^ z.1.val).natDegree ≤ z.1.val * S.U.natDegree := by
        rw [natDegree_pow]; exact Nat.mul_le_mul_left _ dv
      have h2 : (S.U ^ (n - z.1.val)).natDegree ≤ (n - z.1.val) * S.U.natDegree := by
        rw [natDegree_pow]
      apply le_trans (Nat.add_le_add h1 h2)
      rw [← add_mul, Nat.add_sub_of_le (show z.1.val ≤ n by omega)]
  have inj (w : Fin (n + 1) × Fin 2 × Fin (k + 1) → F) (ne : w ≠ 0) : (∑ z, C (w z) * B z) ≠ 0 := by
    let rA (j : Fin (n + 1)) (b : Fin 2) : F[X] := row (fun t => w (j, b, t))
    let W (j : Fin (n + 1)) : F[X] := rA j 1 * Hi + rA j 0
    have hW (j : Fin (n + 1)) (hd : S.U ∣ W j) : rA j 1 = 0 ∧ rA j 0 = 0 :=
      pass (rA j 1) (rA j 0) (row_deg _) (row_deg _) hd
    have hpass (j : Fin (n + 1)) (hd : S.U ∣ W j) : W j = 0 := by
      obtain ⟨h1, h0⟩ := hW j hd
      simp [W, h1, h0]
    intro zero
    have hsum : (∑ j : Fin (n + 1), W j * u ^ j.val * S.U ^ (n - j.val)) = 0 := by
      rw [← zero, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      have mk (b : Fin 2) :
          (∑ t : Fin (k + 1), C (w (j, b, t)) * B (j, b, t)) =
            rA j b * Hi ^ b.val * u ^ j.val * S.U ^ (n - j.val) := by
        unfold rA row
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        unfold B; ring
      rw [mk 0, mk 1]
      unfold W; simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one]; ring
    have z := Pole53.layers f.un f.redU n W hpass hsum
    apply ne
    funext ⟨j, b, t⟩
    obtain ⟨h1, h0⟩ := hW j (by rw [z j]; exact dvd_zero _)
    fin_cases b
    · exact row_zero _ h0 t
    · exact row_zero _ h1 t
  have nc : (c + k + 1) * r < Fintype.card (Fin (n + 1) × Fin 2 × Fin (k + 1)) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using count
  obtain ⟨g, gn, dg, w⟩ := interpolateWith S B 1 (n * S.ℓ) (c + k) r _ pk top inj (by rw [f.len]; exact low) nc
  exact ⟨r, pos, g, gn, dg.trans_lt high, w⟩

private theorem separate62 (y : ℕ) (lo : 2151 ≤ y) (dy : 256 ∣ y) (a : y ≠ 4096) (b : y ≠ 8192) :
    Function.Injective (fun z : Fin (1 + 1) × Fin (16 + 1) × Fin (0 + 1) × Fin (255 + 1) =>
      z.1.val * 8192 + z.2.1.val * y + z.2.2.1.val * 0 + z.2.2.2.val) := by
  have aux (i j i' j' x x' : ℕ) (li : i ≤ 1) (lxx : x ≤ 255) (lx : x' ≤ 255)
      (h : i * 8192 + j * y + x = i' * 8192 + j' * y + x') (li' : i' ≤ 1) : j ≤ j' := by
    by_contra! ne
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le ne.le
    rw [hv, add_mul] at h
    have sm : v ≤ 3 := by
      by_contra! bad
      have bound : 4 * 2151 ≤ v * y := Nat.mul_le_mul bad lo
      omega
    have big : 1 ≤ v := by omega
    interval_cases v <;> omega
  rintro ⟨i, j, k, x⟩ ⟨i', j', k', x'⟩ eq
  simp only [Nat.mul_zero, add_zero] at eq
  have jj := aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq (by omega)
  have jj' := aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq.symm (by omega)
  rw [le_antisymm jj jj'] at eq
  ext <;> dsimp only <;> omega

theorem sep62 (f : Frame S 256 8192 Hi Lo p) : S.U.Separable := by
  have sq (q:F[X]) : (q^2).derivative=0 := by
    rw [pow_two, derivative_mul, mul_comm q, CharTwo.add_self_eq_zero]
  have hd (q:F[X]) : (q^256).derivative=0 := by
    rw [show (256:ℕ)=128*2 by decide,pow_mul,sq]
  have hl : (Lo).derivative=C (η (elt 15106501456131604877)) := by
    simp only [linear,low6,B6444Field.leval,RingHom.comp_apply,derivative_add,derivative_mul,
      derivative_C,derivative_X,sq,mul_zero,mul_one,zero_mul,zero_add,add_zero,map_zero]
  have hu : S.U.derivative=C (η (elt 15106501456131604877))*S.e^S.ℓ := by
    rw [f.eu,f.len,derivative_add,derivative_mul,hd,hd,hl,mul_zero,add_zero,add_zero]
  have zn : (elt 15106501456131604877) ≠ 0 := by decide +kernel
  have nn : η (elt 15106501456131604877) ≠ 0 := fun h=>zn (η.injective (h.trans (map_zero η).symm))
  change IsCoprime S.U S.U.derivative
  rw [hu]
  have u : IsUnit (C (η (elt 15106501456131604877)) : F[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr nn)
  obtain ⟨Q,hQ⟩ := (u.dvd : (C (η (elt 15106501456131604877)) : F[X]) ∣ 1)
  obtain ⟨a,b,e⟩ := f.redU
  refine ⟨a,b*Q,?_⟩
  linear_combination e-(b*S.e^S.ℓ)*hQ

theorem pass62 [IsAlgClosed F] (f : Frame S 256 8192 Hi Lo p)
    {R : Finset F} (rt : B6445Zero.Joint S R)
    (lo : 3200 ≤ S.U.natDegree) (hi : S.U.natDegree ≤ 9344)
    (k : ℕ) (kr : k + max S.e.natDegree p.natDegree < R.card)
    (ku : k + (8319 + 164*S.U.natDegree)/256 < S.U.natDegree)
    (A B : F[X]) (da : A.natDegree ≤ k) (db : B.natDegree ≤ k)
    (dvd : S.U ∣ A * Hi + B) : A = 0 ∧ B = 0 := by
  have u : ∀ x:F, S.U.eval x = 0 → (A * Hi + B).eval x = 0 := by
    obtain ⟨Q,eq⟩ := dvd
    intro x hx
    rw [eq,eval_mul,hx,zero_mul]
  have z : A * p + B * S.e = 0 := by
    apply B6445Zero.vanish_on _ R
    · exact lt_of_le_of_lt ((natDegree_add_le _ _).trans (max_le
        (natDegree_mul_le.trans (Nat.add_le_add da (le_max_right ..)))
        (natDegree_mul_le.trans (Nat.add_le_add db (le_max_left ..))))) kr
    intro x hx
    have j := (rt x hx).1
    have a := u x (rt x hx).2.1
    rw [f.ej,eval_add,eval_mul] at j
    rw [eval_add,eval_mul] at a
    rw [eval_add,eval_mul,eval_mul]
    linear_combination A.eval x*j+S.e.eval x*a-A.eval x*S.e.eval x*(Hi).eval x*CharTwo.two_eq_zero (R:=F)
  have zero : A = 0 := by
    by_contra an
    let T := S.U.roots.toFinset
    have card : T.card = S.U.natDegree := by
      rw [show T=S.U.roots.toFinset from rfl,Multiset.toFinset_card_of_nodup (nodup_roots (sep62 η f)),
        IsAlgClosed.card_roots_eq_natDegree]
    have good : B6445Zero.Joint S (T \ A.roots.toFinset) := by
      intro x hx
      obtain ⟨xT, xA⟩ := Finset.mem_sdiff.mp hx
      have vx : S.U.eval x=0 := (mem_roots f.un).mp (Multiset.mem_toFinset.mp xT)
      have ax : A.eval x≠0 := fun h=>xA (Multiset.mem_toFinset.mpr ((mem_roots an).mpr h))
      have a := u x vx
      have j := congrArg (eval x) z
      rw [eval_add,eval_mul] at a
      rw [eval_add,eval_mul,eval_mul,eval_zero] at j
      refine ⟨?_, vx, ?_⟩
      · apply mul_left_cancel₀ ax
        rw [f.ej,eval_add,eval_mul,mul_zero]
        linear_combination j+S.e.eval x*a-B.eval x*S.e.eval x*CharTwo.two_eq_zero (R:=F)
      intro h
      obtain ⟨C0,D0,cd⟩:=f.redU
      have e0:=congrArg (eval x) cd
      rw [f.len,eval_add,eval_mul,eval_mul,vx,eval_pow,h,zero_pow (by decide),mul_zero,mul_zero,zero_add,eval_one] at e0
      exact zero_ne_one e0
    have c:=B6445Zero.cut_card (Uniform53.price6a η f lo hi) good
    have b:T.card ≤ (T \ A.roots.toFinset).card + A.roots.toFinset.card := Finset.card_le_card_sdiff_add_card
    have d:=A.roots.toFinset_card_le.trans (card_roots' A)
    omega
  rw [zero,zero_mul,zero_add] at z
  exact ⟨zero,(mul_eq_zero.mp z).resolve_right f.en⟩

theorem price62 [IsAlgClosed F] (f : Frame S 256 8192 Hi Lo p)
    {R : Finset F} (rt : B6445Zero.Joint S R) (hi : S.U.natDegree ≤ 8192) :
    3 * R.card ≤ 4300 + S.U.natDegree := by
  have d:=f.top
  by_cases small : S.U.natDegree < 3200
  · have low : R.card ≤ S.U.natDegree := by
      by_contra! h
      exact f.un (B6445Zero.vanish_on S.U R h (fun x hx => (rt _ hx).2.1))
    by_cases epos:0<S.e.natDegree
    · have c := B6445Zero.cut_card (Pole53.at6_9344 η f epos (by omega)) rt
      omega
    by_cases tiny : S.U.natDegree ≤ 2150
    · omega
    have e0:S.e.natDegree=0:=by omega
    have cc:0+max 0 p.natDegree≤32:=by omega
    obtain ⟨u,v⟩:=f.axes e0 (T:=S.U.natDegree) (by omega) cc
    have cut : Cut S ((8447 + 16 * S.U.natDegree) / 29) := by
      apply grid u v (flat S) 1 16 0 255 29 _ (by decide) (by rw [f.len]; decide)
      · exact separate62 _ (by omega) (by omega) (by omega) (by omega)
      · omega
      · decide
    have c:=B6445Zero.cut_card cut rt
    omega
  by_contra! h
  by_cases sm : S.U.natDegree ≤ 4480
  · have c:=B6445Zero.cut_card (Uniform53.price6a η f (by omega) (by omega)) rt
    omega
  by_cases med : S.U.natDegree ≤ 7808
  · have cut := dualLayers1 η f 1500 31 130 255 ((9692+130*S.U.natDegree)/255)
      (by omega) (by decide) (by decide) (by omega) (by decide)
      (pass62 η f rt (by omega) (by omega) 1500 (by omega) (by omega))
    have c := B6445Zero.cut_card cut rt
    omega
  have cut := dualLayers1 η f 2720 32 128 255 ((10912+128*S.U.natDegree)/255)
      (by omega) (by decide) (by decide) (by omega) (by decide)
      (pass62 η f rt (by omega) (by omega) 2720 (by omega) (by omega))
  have c := B6445Zero.cut_card cut rt
  omega

theorem high62 [PerfectRing F 2] (f : Frame S 256 8192 Hi Lo p)
    {R : Finset F} (rt : B6445Zero.Joint S R) (lo : 14208 ≤ S.U.natDegree) :
    3 * R.card ≤ 4550 + S.U.natDegree := by
  have d:=f.top
  by_cases hi:S.U.natDegree ≤ 17152
  · have c:=B6445Zero.cut_card (Narrow61.price61 η f (by omega) hi) rt
    omega
  by_cases med:S.U.natDegree ≤ 20352
  · have hd:(Hi).natDegree=8192:=linear_degree η high6 13 (by decide) (by decide +kernel)
    have cut:=f.rectHiInner61 hd 2 1 800 80 5 ((17184+S.U.natDegree)/5)
      (by omega) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
    have c:=B6445Zero.cut_card cut rt
    omega
  have j:=f.jd
  have b:R.card ≤ S.J.natDegree:=by
    by_contra! h
    exact f.jn (B6445Zero.vanish_on S.J R h (fun x hx=>(rt x hx).1))
  omega

theorem finish_joint62 [IsAlgClosed F] {R : Finset F}
    (f : Frame S 256 8192 Hi Lo p) (rt : B6445Zero.Joint S R) :
    3 * R.card ≤ 4550 + S.U.natDegree := by
  by_cases h:S.U.natDegree≤8192
  · have := price62 η f rt h
    omega
  by_cases l:14208≤S.U.natDegree
  · exact high62 η f rt l
  have t:=f.top
  have lo:8192<S.U.natDegree:=by omega
  have hi:S.U.natDegree≤14080:=by omega
  have lo':8192 < max (256 * S.e.natDegree + 128) (256 * p.natDegree):=by omega
  have hi':max S.e.natDegree p.natDegree ≤ 55:=by omega
  have hd:(Hi).natDegree=8192:=linear_degree η high6 13 (by decide) (by decide +kernel)
  have cop:IsCoprime p S.e:=by
    obtain ⟨u,v,eq⟩:=f.red
    rw[f.ej] at eq
    refine ⟨u,u*Hi+v,?_⟩
    linear_combination eq
  by_cases d16:p.natDegree=S.e.natDegree+16
  · rcases sixteen62 η f.en cop lo' hi' d16 with a|⟨s,a⟩
    · exact NarrowShift62.price f rt hd lo.le hi a
    exact NarrowShift62.price31 f rt hd (by omega) hi a
  by_cases d32:p.natDegree=S.e.natDegree+32
  · rcases thirtytwo62 η f.en cop lo' hi' d32 with a|⟨s,a⟩
    · exact NarrowShift62.price f rt hd lo.le hi a
    exact NarrowShift62.price31 f rt hd (by omega) hi a
  apply NarrowShift62.price f rt hd lo.le hi
  by_cases d8:p.natDegree=S.e.natDegree+8
  · exact eight62 η f.en cop lo' hi' d8
  exact indep62 η f.en cop lo' hi' d8 d16 d32

end StratumAndPrice62
end Narrow62
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end
