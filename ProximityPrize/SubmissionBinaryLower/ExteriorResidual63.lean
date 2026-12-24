import ProximityPrize.SubmissionBinaryLower.ExteriorRates63
import ProximityPrize.SubmissionBinaryLower.ExteriorLayer63
import ProximityPrize.SubmissionBinaryLower.ExteriorOffset63
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Residual63
open Polynomial B6444Field B6407SeedResidue B6445Zero
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation "Hi" => (linear η high6)
local notation "Lo" => (linear η low6)
attribute [local irreducible] linear
private theorem dualLayers1 (f : Frame S 256 8192 Hi Lo p)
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


theorem at3840 [IsAlgClosed F] (f:Split60 S η p) {R:Finset F} (joint:Joint S R)
    (t:S.U.natDegree=3840):3*R.card≤2090+S.U.natDegree:=by
  by_contra! big
  have top:=f.top
  have cut:=dualLayers1 η f 1265 15 127 253 ((9457+127*S.U.natDegree)/253)
    (by omega) (by decide) (by decide) (by omega) (by decide)
    (Narrow62.pass62 η f joint (by omega) (by omega) 1265 (by omega) (by omega))
  have b:=cut_card cut joint
  omega


private theorem spaced (T k n:ℕ) (sk:k≤2047)
    (valid:T=6144 ∨ 10240≤T ∧ T≤14336):
    Function.Injective (fun z:Fin (2+1) × Fin (n+1) × Fin (0+1) × Fin (k+1) =>
      z.1.val*8192+z.2.1.val*T+z.2.2.1.val*0+z.2.2.2.val):=by
  have aux (i j i' j' x x':ℕ) (li:i≤2) (lx:x≤k) (lx':x'≤k)
      (eq:i*8192+j*T+x=i'*8192+j'*T+x') (li':i'≤2):j≤j':=by
    by_contra! ne
    obtain ⟨u,hu⟩:=Nat.exists_eq_add_of_le ne.le
    rw[hu,add_mul] at eq
    have small:u≤2:=by
      by_contra! big
      have low:3*6144≤u*T:=Nat.mul_le_mul big (by omega)
      omega
    have pos:1≤u:=by omega
    interval_cases u <;> omega
  rintro ⟨i,j,a,x⟩ ⟨i',j',a',x'⟩ eq
  simp only [Nat.mul_zero,add_zero] at eq
  have jj:=aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq (by omega)
  have jj':=aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq.symm (by omega)
  rw[le_antisymm jj jj'] at eq
  ext <;> dsimp only <;> omega

def FourGaps (d t:ℕ):Prop:=t=d+4 ∨ t=d+8 ∨ t=d+16 ∨ t=d+32

theorem four_gaps (f:Split60 S η p) {R:Finset F} (joint:Joint S R)
    (bad:Rank63.Exceptional S.e.natDegree p.natDegree)
    (exactDeg:S.U.natDegree=256*p.natDegree)
    (hi:p.natDegree≤61) (need:2090+S.U.natDegree<3*R.card):
    FourGaps S.e.natDegree p.natDegree:=by
  by_contra no
  let T:=256*(p.natDegree-S.e.natDegree)
  have valid:T=6144 ∨ 10240≤T ∧ T≤14336:=by
    unfold FourGaps at no
    unfold Rank63.Exceptional at bad
    unfold T
    rcases bad with h|⟨h,a,ha⟩ <;> omega
  have du:S.U.natDegree=256*S.e.natDegree+T:=by unfold T at *;omega
  have dh:(linear η high6).natDegree=8192:=linear_degree η high6 13 (by decide) (by decide +kernel)
  have hn:(linear η high6)≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
  obtain ⟨h0,h1⟩:=f.hiAxis61 dh (by decide) p.natDegree (by omega)
  have u:Axis S 1 0 p.natDegree 0 8192:=
    ⟨⟨1,one_ne_zero,natDegree_one,h0⟩,⟨linear η high6,hn,dh,h1⟩⟩
  have v:Axis S 0 256 0 (256*S.e.natDegree) T:=
    (f.axes (c:=S.e.natDegree+max S.e.natDegree p.natDegree) rfl du (le_refl _)).2
  by_cases sm:p.natDegree≤51
  · have cut:=grid u v (flat S) 2 6 0 (40*p.natDegree) 20
      ((16384+6*S.U.natDegree+40*p.natDegree)/20)
      (by decide) (by rw[f.len];decide) (spaced T _ _ (by omega) valid) (by omega) (by omega)
    have cr:=cut_card cut joint
    omega
  have cut:=grid u v (flat S) 2 4 0 (28*p.natDegree) 14
    ((16384+4*S.U.natDegree+28*p.natDegree)/14)
    (by decide) (by rw[f.len];decide) (spaced T _ _ (by omega) valid) (by omega) (by omega)
  have cr:=cut_card cut joint
  omega

private theorem spacing4 (m k:ℕ) (sk:k<1024):
    Function.Injective (fun z:Fin (m+1) × Fin (7+1) × Fin (0+1) × Fin (k+1) =>
      z.1.val*8192+z.2.1.val*1024+z.2.2.1.val*0+z.2.2.2.val):=by
  rintro ⟨i,j,a,x⟩ ⟨i',j',a',x'⟩ eq
  simp only [Nat.mul_zero,add_zero] at eq
  ext <;> dsimp only <;> omega

private theorem exclude4 (f:Split60 S η p) {R:Finset F} (joint:Joint S R)
    (exactDeg:S.U.natDegree=256*p.natDegree)
    (need:2090+S.U.natDegree<3*R.card)
    (gap:p.natDegree=S.e.natDegree+4)
    (lo:16≤p.natDegree) (hi:p.natDegree≤60):False:=by
  have dh:(linear η high6).natDegree=8192:=linear_degree η high6 13 (by decide) (by decide +kernel)
  have hn:(linear η high6)≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
  obtain ⟨h0,h1⟩:=f.hiAxis61 dh (by decide) p.natDegree (by omega)
  have u:Axis S 1 0 p.natDegree 0 8192:=
    ⟨⟨1,one_ne_zero,natDegree_one,h0⟩,⟨linear η high6,hn,dh,h1⟩⟩
  have du:S.U.natDegree=256*S.e.natDegree+1024:=by omega
  have v:Axis S 0 256 0 (256*S.e.natDegree) 1024:=
    (f.axes (c:=S.e.natDegree+max S.e.natDegree p.natDegree) rfl du (le_refl _)).2
  by_cases le60:p.natDegree≤60
  · have cut:=grid u v (flat S) 3 7 0 (13*p.natDegree) 26
      ((24576+7*S.U.natDegree+13*p.natDegree)/26)
      (by decide) (by rw[f.len];decide) (spacing4 _ _ (by omega)) (by omega) (by omega)
    have cr:=cut_card cut joint
    omega
  omega

private theorem spacing8 (m k:ℕ) (sk:k<2048):
    Function.Injective (fun z:Fin (m+1) × Fin (3+1) × Fin (0+1) × Fin (k+1) =>
      z.1.val*8192+z.2.1.val*2048+z.2.2.1.val*0+z.2.2.2.val):=by
  rintro ⟨i,j,a,x⟩ ⟨i',j',a',x'⟩ eq
  simp only [Nat.mul_zero,add_zero] at eq
  ext <;> dsimp only <;> omega

private theorem exclude8 (f:Split60 S η p) {R:Finset F} (joint:Joint S R)
    (exactDeg:S.U.natDegree=256*p.natDegree)
    (need:2090+S.U.natDegree<3*R.card)
    (gap:p.natDegree=S.e.natDegree+8)
    (lo:22≤p.natDegree) (hi:p.natDegree≤60):False:=by
  have dh:(linear η high6).natDegree=8192:=linear_degree η high6 13 (by decide) (by decide +kernel)
  have hn:(linear η high6)≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
  obtain ⟨h0,h1⟩:=f.hiAxis61 dh (by decide) p.natDegree (by omega)
  have u:Axis S 1 0 p.natDegree 0 8192:=
    ⟨⟨1,one_ne_zero,natDegree_one,h0⟩,⟨linear η high6,hn,dh,h1⟩⟩
  have du:S.U.natDegree=256*S.e.natDegree+2048:=by omega
  have v:Axis S 0 256 0 (256*S.e.natDegree) 2048:=
    (f.axes (c:=S.e.natDegree+max S.e.natDegree p.natDegree) rfl du (le_refl _)).2
  by_cases le22:p.natDegree≤22
  · have cut:=grid u v (flat S) 8 3 0 (88*p.natDegree) 33
      ((65536+3*S.U.natDegree+88*p.natDegree)/33)
      (by decide) (by rw[f.len];decide) (spacing8 _ _ (by omega)) (by omega) (by omega)
    have cr:=cut_card cut joint
    omega
  by_cases le27:p.natDegree≤27
  · have cut:=grid u v (flat S) 7 3 0 (68*p.natDegree) 29
      ((57344+3*S.U.natDegree+68*p.natDegree)/29)
      (by decide) (by rw[f.len];decide) (spacing8 _ _ (by omega)) (by omega) (by omega)
    have cr:=cut_card cut joint
    omega
  by_cases le60:p.natDegree≤60
  · have cut:=grid u v (flat S) 7 3 0 (31*p.natDegree) 26
      ((57344+3*S.U.natDegree+31*p.natDegree)/26)
      (by decide) (by rw[f.len];decide) (spacing8 _ _ (by omega)) (by omega) (by omega)
    have cr:=cut_card cut joint
    omega
  omega

private theorem spacing16 (m k:ℕ) (sk:k<4096):
    Function.Injective (fun z:Fin (m+1) × Fin (1+1) × Fin (0+1) × Fin (k+1) =>
      z.1.val*8192+z.2.1.val*4096+z.2.2.1.val*0+z.2.2.2.val):=by
  rintro ⟨i,j,a,x⟩ ⟨i',j',a',x'⟩ eq
  simp only [Nat.mul_zero,add_zero] at eq
  ext <;> dsimp only <;> omega

private theorem exclude16 (f:Split60 S η p) {R:Finset F} (joint:Joint S R)
    (exactDeg:S.U.natDegree=256*p.natDegree)
    (need:2090+S.U.natDegree<3*R.card)
    (gap:p.natDegree=S.e.natDegree+16)
    (lo:52≤p.natDegree) (hi:p.natDegree≤60):False:=by
  have dh:(linear η high6).natDegree=8192:=linear_degree η high6 13 (by decide) (by decide +kernel)
  have hn:(linear η high6)≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
  obtain ⟨h0,h1⟩:=f.hiAxis61 dh (by decide) p.natDegree (by omega)
  have u:Axis S 1 0 p.natDegree 0 8192:=
    ⟨⟨1,one_ne_zero,natDegree_one,h0⟩,⟨linear η high6,hn,dh,h1⟩⟩
  have du:S.U.natDegree=256*S.e.natDegree+4096:=by omega
  have v:Axis S 0 256 0 (256*S.e.natDegree) 4096:=
    (f.axes (c:=S.e.natDegree+max S.e.natDegree p.natDegree) rfl du (le_refl _)).2
  by_cases le52:p.natDegree≤52
  · have cut:=grid u v (flat S) 6 1 0 (78*p.natDegree) 13
      ((49152+1*S.U.natDegree+78*p.natDegree)/13)
      (by decide) (by rw[f.len];decide) (spacing16 _ _ (by omega)) (by omega) (by omega)
    have cr:=cut_card cut joint
    omega
  by_cases le60:p.natDegree≤60
  · have cut:=grid u v (flat S) 8 1 0 (64*p.natDegree) 16
      ((65536+1*S.U.natDegree+64*p.natDegree)/16)
      (by decide) (by rw[f.len];decide) (spacing16 _ _ (by omega)) (by omega) (by omega)
    have cr:=cut_card cut joint
    omega
  omega

def Bands (d t:ℕ):Prop:=
  (t=d+8 ∧ t≤21) ∨ (t=d+16 ∧ t≤51) ∨ t=d+32

theorem bands (f:Split60 S η p) {R:Finset F} (joint:Joint S R)
    (exactDeg:S.U.natDegree=256*p.natDegree)
    (need:2090+S.U.natDegree<3*R.card) (lo:16≤p.natDegree) (hi:p.natDegree≤60)
    (gaps:FourGaps S.e.natDegree p.natDegree):Bands S.e.natDegree p.natDegree:=by
  rcases gaps with gap|gap|gap|gap
  · exact (exclude4 η f joint exactDeg need gap lo hi).elim
  · left
    exact ⟨gap,by by_contra! l;exact exclude8 η f joint exactDeg need gap l hi⟩
  · right;left
    exact ⟨gap,by by_contra! l;exact exclude16 η f joint exactDeg need gap l hi⟩
  · exact Or.inr (Or.inr gap)

private theorem low_axis {h p:F[X]} (ej:S.J=h*S.e+p) (high:AddPoly h) (c : ℕ)
    (cc : max S.e.natDegree p.natDegree ≤ c) :
    Packed S 1 0 c (1 : F[X]) ∧ Packed S 1 0 c h := by
  have e0 : Packed S 1 0 c (1 : F[X]) := by
    refine ⟨here S.e, (here_deg S.e).trans ((le_max_left _ _).trans cc), ?_⟩
    intro R _ _ σ x y nil hJ hU he
    rw [map_one, see_here, pow_one, pow_zero, mul_one, one_mul]
  have e1 : Packed S 1 0 c h := by
    refine ⟨here S.e * C h - here p, ?_, ?_⟩
    · apply (natDegree_sub_le _ _).trans
      apply le_trans _ cc
      apply max_le_max _ (here_deg p)
      exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
    intro R _ _ σ x y nil hJ hU he
    rw [ej, eval₂_add, eval₂_mul] at hJ
    simp only [pow_one, pow_zero, one_mul, map_sub, map_mul, see_here, see_eval]
    change S.e.eval₂ σ x * (h.eval₂ σ (x + y)) = _
    rw [high R σ x y]
    linear_combination hJ
  exact ⟨e0, e1⟩


private theorem last8 (f:Split60 S η p) {R:Finset F} (rt:Joint S R)
    (exactDeg:S.U.natDegree=256*p.natDegree) (need:2090+S.U.natDegree<3*R.card)
    (u:Axis S 1 0 S.e.natDegree 0 8192) (gap:p.natDegree=S.e.natDegree+8)
    (lo:20≤p.natDegree) (hi:p.natDegree≤21):False:=by
  have du:S.U.natDegree=256*S.e.natDegree+2048:=by omega
  have v:Axis S 0 256 0 (256*S.e.natDegree) 2048:=
    (f.axes (c:=S.e.natDegree+max S.e.natDegree p.natDegree) rfl du (le_refl _)).2
  by_cases le20:p.natDegree≤20
  · have cut:=grid u v (flat S) 11 3 0 (165*S.e.natDegree) 45
      ((90112+3*S.U.natDegree+165*S.e.natDegree)/45)
      (by decide) (by rw[f.len];decide) (spacing8 _ _ (by omega)) (by omega) (by omega)
    have cr:=cut_card cut rt
    omega
  by_cases le21:p.natDegree≤21
  · have cut:=grid u v (flat S) 9 3 0 (111*S.e.natDegree) 37
      ((73728+3*S.U.natDegree+111*S.e.natDegree)/37)
      (by decide) (by rw[f.len];decide) (spacing8 _ _ (by omega)) (by omega) (by omega)
    have cr:=cut_card cut rt
    omega
  omega

private theorem last16 (f:Split60 S η p) {R:Finset F} (rt:Joint S R)
    (exactDeg:S.U.natDegree=256*p.natDegree) (need:2090+S.U.natDegree<3*R.card)
    (u:Axis S 1 0 S.e.natDegree 0 8192) (gap:p.natDegree=S.e.natDegree+16)
    (lo:49≤p.natDegree) (hi:p.natDegree≤51):False:=by
  have du:S.U.natDegree=256*S.e.natDegree+4096:=by omega
  have v:Axis S 0 256 0 (256*S.e.natDegree) 4096:=
    (f.axes (c:=S.e.natDegree+max S.e.natDegree p.natDegree) rfl du (le_refl _)).2
  by_cases le49:p.natDegree≤49
  · have cut:=grid u v (flat S) 11 1 0 (121*S.e.natDegree) 22
      ((90112+1*S.U.natDegree+121*S.e.natDegree)/22)
      (by decide) (by rw[f.len];decide) (spacing16 _ _ (by omega)) (by omega) (by omega)
    have cr:=cut_card cut rt
    omega
  by_cases le51:p.natDegree≤51
  · have cut:=grid u v (flat S) 9 1 0 (81*S.e.natDegree) 18
      ((73728+1*S.U.natDegree+81*S.e.natDegree)/18)
      (by decide) (by rw[f.len];decide) (spacing16 _ _ (by omega)) (by omega) (by omega)
    have cr:=cut_card cut rt
    omega
  omega

def Tighter (d t:ℕ):Prop:=
    (t=d+8 ∧ t≤19) ∨ (t=d+16 ∧ t≤48) ∨ t=d+32

theorem normalize [IsAlgClosed F] (f:Split60 S η p) {R:Finset F} (rt:Joint S R)
    (exactDeg:S.U.natDegree=256*p.natDegree) (need:2090+S.U.natDegree<3*R.card)
    (old:Bands S.e.natDegree p.natDegree)
    (aligned:Offset63.Align η S.e p)
    (dep:¬Shift63.Independent S.e (S.e*Hi+p) Lo):
    Rank63.Normal S.e p 0 ∧ Tighter S.e.natDegree p.natDegree:=by
  have start:Rank63.Normal S.e p 16:=by
    by_cases top:p.natDegree=S.e.natDegree+32
    · obtain ⟨c,hc⟩:=aligned top
      refine ⟨C c*linear η Narrow61.top61,p-C c*(S.e*linear η Narrow61.top61),
        Rank63.sparse_scale c (sparse_linear _ _),?_,?_,by ring,?_⟩
      · intro R _ _ σ x y
        simp only [eval₂_mul,eval₂_C,add_linear η Narrow61.top61 R σ x y,mul_add]
      · exact (natDegree_C_mul_le _ _).trans (linear_degree_le η Narrow61.top61 5 (by decide))
      · exact le_of_eq hc
    unfold Bands at old
    exact ⟨0,p,sparse_small (by simp),by intro R _ _ σ x y;simp,by simp,by simp,by omega⟩
  have norm:=Rank63.normal η f.en dep start
  refine ⟨norm,?_⟩
  obtain ⟨Q,r,sp,add,cap,pr,dr⟩:=norm
  have h: S.J=(Hi+Q)*S.e+r:=by rw[f.ej,pr];ring
  have ah:AddPoly (Hi+Q):=by
    intro R _ _ σ x y
    rw[eval₂_add,f.high R σ x y,add R σ x y,eval₂_add,eval₂_add]
    ring
  have dh:(Hi).natDegree=8192:=linear_degree η high6 13 (by decide) (by decide +kernel)
  have dx:(Hi+Q).natDegree=8192:=by rw[natDegree_add_eq_left_of_natDegree_lt (by omega),dh]
  have hx:Hi+Q≠0:=by intro z;rw[z,natDegree_zero] at dx;omega
  obtain ⟨u₀,u₁⟩:=low_axis h ah S.e.natDegree (by omega)
  have u:Axis S 1 0 S.e.natDegree 0 8192:=
    ⟨⟨1,one_ne_zero,natDegree_one,u₀⟩,⟨Hi+Q,hx,dx,u₁⟩⟩
  rcases old with ⟨gap,hi⟩|⟨gap,hi⟩|gap
  · exact Or.inl ⟨gap,by by_contra! lo;exact last8 η f rt exactDeg need u gap lo hi⟩
  · exact Or.inr (Or.inl ⟨gap,by by_contra! lo;exact last16 η f rt exactDeg need u gap lo hi⟩)
  exact Or.inr (Or.inr gap)

def Detailed (B J D:F[X]) (R:Finset F) (m ex v off h:ℕ):Prop:=
 2090+h<2*m+2*ex+16*v+4*off ∧ 2*m+2*ex+16*v+4*off≤4550+h ∧
 R.card≤m ∧ ∃ (η:BF64 →+* F) (S:Source F) (p g:F[X]),
  Split60 S η p ∧ g≠0 ∧ J=g*S.J^(2^8) ∧ D=g*S.e^(2^8) ∧
  S.U.natDegree+g.natDegree=B.natDegree ∧ g.derivative=0 ∧ Joint S R ∧
  4*m+2*ex+16*v+4*off≤g.natDegree+4*R.card ∧
  2090+S.U.natDegree+m<4*R.card ∧ 3*R.card≤4550+S.U.natDegree ∧
  R.card≤S.U.natDegree ∧ R.card≤S.J.natDegree ∧
  1024≤S.U.natDegree ∧ S.U.natDegree≤22784 ∧
  (0<S.e.natDegree → 2048≤S.U.natDegree) ∧
  4096≤S.U.natDegree ∧ S.U.natDegree≤15360 ∧ S.U.natDegree=256*p.natDegree ∧
  16≤p.natDegree ∧ p.natDegree≤60 ∧ Rank63.Exceptional S.e.natDegree p.natDegree ∧
  FourGaps S.e.natDegree p.natDegree ∧ Bands S.e.natDegree p.natDegree ∧ Rank63.Tail32 η S.e p ∧ Offset63.Align η S.e p ∧ Offset63.Both η S.e p ∧
  Rank63.Normal S.e p 0 ∧ Tighter S.e.natDegree p.natDegree ∧ Factor63.Short S (linear η high6) p ∧
  ¬Shift63.Independent S.e (S.e*linear η high6+p) (linear η low6)

theorem detailed [IsAlgClosed F] {B J D:F[X]} {R:Finset F} {m ex v off h:ℕ}
    (w:JetWindow63 B J D R m ex v off h) (bd:B.natDegree≤m+h):
    2063≤R.card ∧ R.card≤6470 ∧ m≤8669 ∧ 4096≤m+h ∧ Detailed B J D R m ex v off h:=by
  obtain ⟨first,old,sub,η,S,p,g,f,gn,ej,ed,dy,dg,joint,cost,miss,high,u,j,lb,ub,ep⟩:=w
  have hu:3840≤S.U.natDegree:=by
    by_contra! small
    have price:=Exterior63.low_price63 η f joint (by omega) small ep
    omega
  have hd:S.U.natDegree≤17920:=by
    by_contra! big
    have price:=Exterior63.high_price63 η f joint big ub
    omega
  have need:2090+S.U.natDegree<3*R.card:=by omega
  obtain ⟨hi,short⟩:=Factor63.short_complement η f joint hu hd need
  have dep:¬Shift63.Independent S.e (S.e*linear η high6+p) (linear η low6):=by
    intro ind
    have dh:(linear η high6).natDegree=8192:=linear_degree η high6 13 (by decide) (by decide +kernel)
    exact (not_le_of_gt need) (Shift63.price f joint dh hu hd ind)
  have bad:Rank63.Exceptional S.e.natDegree p.natDegree:=by
    by_contra no
    exact dep (Rank63.independent η f.en no)
  have exactDeg:S.U.natDegree=256*p.natDegree:=by
    have top:=f.top
    unfold Rank63.Exceptional at bad
    omega
  have dz:S.U.natDegree≠3840:=fun e=>not_le_of_gt need (at3840 η f joint e)
  have gaps:=four_gaps η f joint bad exactDeg (by omega) need
  have narrow:S.U.natDegree≤15360:=by
    obtain ⟨a,b,_,_,_,_,drop⟩:=short
    clear * - hi exactDeg gaps drop
    unfold FourGaps at gaps
    omega
  have size:R.card≤6470 ∧ m≤8669:=by
    by_cases sm:S.U.natDegree≤14080
    · omega
    have better:=cut_card (Factor63.price_edge63 η f (by omega) (by omega)) joint
    omega
  have widths:=bands η f joint exactDeg need (by omega) (by omega) gaps
  have aligned:=Offset63.align η f joint need (by omega) dep
  have clean:=normalize η f joint exactDeg need widths aligned dep
  have together:=Offset63.both η f joint (by omega) (by
    unfold Bands at widths
    omega) need aligned
  exact ⟨by omega,size.1,size.2,by omega,first,old,sub,η,S,p,g,f,gn,ej,ed,dy,dg,joint,
    cost,miss,high,u,j,lb,ub,ep,by omega,by omega,exactDeg,by omega,by omega,bad,gaps,bands η f joint exactDeg need (by omega) (by omega) gaps,Rank63.tail32 η f.en dep,
    aligned,together,clean.1,clean.2,short,dep⟩
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Residual63
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open B6443Zero B6444Field
open B6430ZeroMiddleDirect B6430Wall1Hasse2
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401KerDOrders
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors B6407ZeroMiddle
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open B6407H16Total (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
open B6407NativePlace (nativeFiniteOneSites slope_fibre_zero_iff_of_positive)
def NativeDetailed63 (D:KerD45Data) (h off:ℕ):Prop:=
 ∃ H:L[X], H≠0 ∧ z43_rhs D=z43_lhs D*H ∧ H.natDegree≤h ∧
  B6444Jet.Residual63.Detailed (H*z43_poly (z43_sites D 1)) (z43J D H)
    (H*z43_poly (z43_sites D 1)).derivative
    ((z43_sites D 1).filter (fun x=>H.rootMultiplicity x=0))
    D.n1 (nativeExceptional D) D.n3 off h
theorem native_detailed63 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {h off:ℕ} (w:NativeJetWindow63 D h off):
  2063≤(nativeFiniteOneSites D).card ∧ 2063≤D.n1 ∧ D.n1≤8669 ∧ 4096≤D.n1+h ∧ NativeDetailed63 D h off:=by
 obtain ⟨H,hn,eq,dh,jet⟩:=w
 have hb:(H*z43_poly (z43_sites D 1)).natDegree≤D.n1+h:=by
  rw[natDegree_mul hn (z43_poly_n _),z43_poly_deg,z43_first]
  omega
 have bounds:=B6444Jet.Residual63.detailed jet hb
 have many:=bounds.1.trans jet.2.2.1
 have sub:((z43_sites D 1).filter (fun x=>H.rootMultiplicity x=0)) ⊆
    (nativeFiniteOneSites D).map z43_node:=by
  intro x xc
  obtain ⟨xs,hx⟩:=Finset.mem_filter.mp xc
  have lead:=(z43_good S mid cap R T normal hn eq x xs hx).1
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp xs
  have ki:D.k i=1:=(Finset.mem_filter.mp hi).2
  have hv:((D.gj 2).map ι).eval (ι (BinaryIRSProfile.domain i))=0:=
   (rootMultiplicity_pos (z43_an D)).mp lead
  rw[eval_map_apply] at hv
  have az:=ι.injective (hv.trans (map_zero ι).symm)
  exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ki,
   (slope_fibre_zero_iff_of_positive (D:=D) i (by omega) (by omega)).mpr
    ⟨az,by simp[mid]⟩⟩,rfl⟩
 have fin:=Finset.card_le_card sub
 rw[Finset.card_map] at fin
 exact ⟨bounds.1.trans fin,many,bounds.2.2.1,bounds.2.2.2.1,H,hn,eq,dh,bounds.2.2.2.2⟩
end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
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
def NativeSharp63 (D:KerD45Data):Prop:=
 Sparse63 D ∧
 let h:=8*(D.W_F-5242874)+12*D.n0+7*D.n1-2097176
 133*h+214*D.n1+919*D.n0<21555000+1040*D.n3 ∧
 ∃ outside:Finset (AlgebraicClosure K),
  (∀ x∈outside,(∀ i:I,B6407ExteriorNative.ι (BinaryIRSProfile.domain i)≠x) ∧
    ((D.gj 2).map B6407ExteriorNative.ι).eval x=0 ∧
    ((D.gj 0).map B6407ExteriorNative.ι).eval x=0) ∧
  B6445Zero.NativeDetailed63 D h outside.card ∧
  35*h<93*D.n1+32*(2*B6407H16Total.nativeExceptional D+16*D.n3+4*outside.card) ∧
  2084000+1000*h<1995*D.n1+1847*B6407H16Total.nativeExceptional D+9871*D.n3+1738*outside.card
theorem payment_or_sharp63 (price:B6445Zero.JointPrice62 (AlgebraicClosure K)) (hq:q=1∨q=2) (window:ResidualWindow f)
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
  (1000000<S.card ∧ NativeSharp63 d.D ∧ 2063≤(nativeFiniteOneSites d.D).card ∧
   2063≤d.D.n1 ∧ d.D.n1≤8669 ∧ 4096≤d.D.n1+(8*(d.D.W_F-5242874)+12*d.D.n0+7*d.D.n1-2097176)):=by
 rcases payment_or_native_window63 price hq window geom derivativeGate plane native gap
    hz d low s mid clean R T normal den red stable with pay|⟨many,win⟩
 ·exact Or.inl pay
 have saved:=win
 obtain ⟨small,outside,common,jet,alt⟩:=win
 obtain ⟨fin,first,last,room,full⟩:=B6445Zero.native_detailed63 s mid low.orderCap R T normal jet
 have sparse:=sparse63 saved (by omega) (by omega) (by omega)
 exact Or.inr ⟨many,⟨sparse,small,outside,common,full,alt⟩,fin,first,last,room⟩

theorem payment_given_sharp63 (price:B6445Zero.JointPrice62 (AlgebraicClosure K)) (hq:q=1∨q=2) (window:ResidualWindow f)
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
  (closed:1000000<S.card → 2063≤(nativeFiniteOneSites d.D).card → 2063≤d.D.n1 →
    d.D.n1≤8669 → 4096≤d.D.n1+(8*(d.D.W_F-5242874)+12*d.D.n0+7*d.D.n1-2097176) →
    ¬NativeSharp63 d.D):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 rcases payment_or_sharp63 price hq window geom derivativeGate plane native gap
   hz d low s mid clean R T normal den red stable with pay|⟨many,win,fin,first,last,room⟩
 ·exact pay
 exact (closed many fin first last room win).elim

end
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
