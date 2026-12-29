import ProximityPrize.SubmissionBinaryLower.GradedShearResultant6407
import ProximityPrize.SubmissionBinaryLower.Narrow61Base
set_option Elab.async false
set_option linter.all false
noncomputable section
section
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ucw uoI
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F]
section
variable {S:Source F} {h l p:F[X]}
private def uAe7 (h u v:F[X]) (m k:ℕ) (i:Fin (m+1) × Bool × Fin (k+1)):F[X] :=
 h^i.1.val*pick u v i.2.1*Polynomial.X^i.2.2.val
private theorem uCHv {ι:Type} [Fintype ι] (P:ι->F[X])
 (nn:∀i,P i≠0) (sep:Function.Injective (fun i=>(P i).natDegree))
 (w:ι->F) (ne:w≠0):(∑ i,C (w i)*P i)≠0:=by
 classical
 intro eq
 obtain ⟨k,n⟩:∃k,w k≠0:=by by_contra! h; exact ne (funext h)
 have live:(Finset.univ.filter (fun i=>w i≠0)).Nonempty:=⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩⟩
 obtain ⟨i,hi,top⟩:=Finset.exists_max_image _ (fun i=>(P i).natDegree) live
 have wi:=(Finset.mem_filter.mp hi).2
 have e:=congrArg (fun f:F[X]=>f.coeff (P i).natDegree) eq
 rw[finsetSum_coeff,coeff_zero,Finset.sum_eq_single i] at e
 ·rw[coeff_C_mul] at e
  exact (mul_ne_zero wi (leadingCoeff_ne_zero.mpr (nn i))) e
 ·intro j _ hji
  rw[coeff_C_mul]
  by_cases wj:w j=0
  ·rw[wj,zero_mul]
  have lt:=lt_of_le_of_ne (top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,wj⟩)) (fun eq=>hji (sep eq))
  rw[coeff_eq_zero_of_natDegree_lt lt,mul_zero]
 ·simp
theorem Frame.uCHt (f:Frame S 256 8192 h l p) (hd:h.natDegree=8192)
 (m c k r M:ℕ) (cc:max S.e.natDegree p.natDegree<=c)
 (dk:k<=1218) (gap:S.U.natDegree=256*S.e.natDegree+2048 \/ S.U.natDegree=256*S.e.natDegree+4096)
 (pos:0<r) (low:r<=256) (high:m*8192+S.U.natDegree+k<(M+1)*r)
 (count:(m*c+k+1)*r<(m+1)*(2*(k+1))):Cut S M:=by
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at hd;omega
 have e0:Packed S 1 0 c (1:F[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let R:=uAe7 h S.U (S.e^S.ℓ) m k
 have pk (z):Packed S m S.ℓ (m*c+k) (R z):=by
  have a:Packed S m 0 (m*c) (h^z.1.val):=by
   have q:=(e0.pow (m-z.1.val)).mul (e1.pow z.1.val)
   rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <-add_mul,Nat.sub_add_cancel (show z.1.val<=m by omega)] at q
   exact q
  have b:Packed S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
  simpa [R,uAe7] using ((a.mul b).shift z.2.2.val).raise
   (show m*c+0+z.2.2.val<=m*c+k by omega)
 have top (z):(R z).natDegree<=m*8192+S.U.natDegree+k:=by
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  ·apply natDegree_mul_le.trans
   refine Nat.add_le_add ?_ (by unfold pick;split;exact le_rfl;exact dv)
   rw[natDegree_pow,hd]
   exact Nat.mul_le_mul_right 8192 (by omega)
  rw[natDegree_X_pow];omega
 have nc:(m*c+k+1)*r<Fintype.card (Fin (m+1) × Bool × Fin (k+1)):=by
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using count
 have nz (b:Bool):pick S.U (S.e^S.ℓ) b≠0:=by
  unfold pick;split;exact f.un;exact pow_ne_zero _ f.en
 have nn (i):R i≠0:=mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn) (nz _)) (pow_ne_zero _ X_ne_zero)
 have deg (i:Fin (m+1)) (b:Bool) (t:Fin (k+1)):
   (R (i,b,t)).natDegree=i.val*8192+(if b then S.U.natDegree else 256*S.e.natDegree)+t.val:=by
  unfold R uAe7
  simp only
  rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ hn) (nz _)) (pow_ne_zero _ X_ne_zero),
    natDegree_mul (pow_ne_zero _ hn) (nz _),natDegree_pow,hd,natDegree_X_pow]
  unfold pick;split; rfl;rw[natDegree_pow,f.len]
 have distinct:Function.Injective (fun z=>(R z).natDegree):=by
  rintro ⟨i,b,t⟩ ⟨j,d,u⟩ eq
  dsimp only at eq
  rw[deg,deg] at eq
  cases b <;> cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq] at eq ⊢ <;> first | omega | exact ⟨Fin.ext (by omega),True.intro,Fin.ext (by omega)⟩
 obtain ⟨g,gn,dg,w⟩:=interpolateWith S R m S.ℓ (m*c+k) r _ pk top
   (uCHv R nn distinct) (by rwa [f.len]) nc
 exact ⟨r,pos,g,gn,dg.trans_lt high,w⟩
end
namespace uADQ
section StratumAndPrice61
variable [CharP F 2]
theorem uAeQ (i : ℕ) (p q : F[X]) :
    residue 256 i (p * q ^ 256) = residue 256 i p * q ^ 256 := by
  ext n
  rw [coeff_residue, coeff_mul, coeff_mul]
  split_ifs with h
  · apply Finset.sum_congr rfl
    rintro ⟨u, v⟩ mem
    have eq : u + v = n := Finset.mem_antidiagonal.mp mem
    dsimp only
    by_cases z : (q ^ 256).coeff v = 0
    · rw [z, mul_zero, mul_zero]
    obtain ⟨k, hk, _⟩ := uiL q 8 v (by simpa using z)
    norm_num at hk
    rw [coeff_residue, ite_eq_left (show u % 256 = i by omega)]
  · symm
    apply Finset.sum_eq_zero
    rintro ⟨u, v⟩ mem
    have eq : u + v = n := Finset.mem_antidiagonal.mp mem
    dsimp only
    by_cases z : (q ^ 256).coeff v = 0
    · rw [z, mul_zero]
    obtain ⟨k, hk, _⟩ := uiL q 8 v (by simpa using z)
    norm_num at hk
    rw [coeff_residue, ite_eq_right (show u % 256 ≠ i by omega), zero_mul]
private theorem uq5 [PerfectRing F 2] (i : ℕ) (p : F[X]) :
    ∃ q : F[X], residue 256 i p = Polynomial.X ^ i * q ^ 256 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ea⟩ := hp
    obtain ⟨b, eb⟩ := hq
    exact ⟨a + b, by rw [residue_add, ea, eb, show (256 : ℕ) = 2 ^ 8 by decide, add_pow_char_pow _ _ 2, mul_add]⟩
  | monomial n c =>
    by_cases eq : n % 256 = i
    · have h : residue 256 i (monomial n c) = monomial n c := by
        ext j
        by_cases k : n = j
        · subst j; simp [coeff_residue, eq]
        · simp [coeff_residue, coeff_monomial, k]
      let z := ((frobeniusEquiv F 2).symm^[8]) c
      have d : z ^ 256 = c := iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 8
      refine ⟨C z * Polynomial.X ^ (n / 256), ?_⟩
      rw [h, <- C_mul_X_pow_eq_monomial, mul_pow, <- map_pow, d, <- pow_mul, mul_left_comm, <- pow_add,
        show i + n / 256 * 256 = n by omega]
    · refine ⟨0, ?_⟩
      rw [zero_pow (by decide : (256 : ℕ) ≠ 0), mul_zero]
      ext j
      by_cases k : n = j
      · subst j; simp [coeff_residue, eq]
      · simp [coeff_residue, coeff_monomial, k]
theorem uxG [PerfectRing F 2] (i : ℕ) (p : F[X]) :
    ∃ q : F[X], residue 256 i p = Polynomial.X ^ i * q ^ 256 /\ 256 * q.natDegree <= p.natDegree := by
  obtain ⟨q, e⟩ := uq5 i p
  refine ⟨q, e, ?_⟩
  by_cases zero : q = 0
  · simp [zero]
  have bound : (residue 256 i p).natDegree <= p.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    simp [coeff_residue, coeff_eq_zero_of_natDegree_lt hj]
  rw [e, natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
    natDegree_X_pow, natDegree_pow] at bound
  omega
private theorem uAXY {A2 A1 C0 W p h a2 a1 c0 w : F[X]} {i : ℕ}
    (dA1 : A1.natDegree <= 800) (dC0 : C0.natDegree <= 1060) (dW : W.natDegree <= 7075)
    (dh : h.natDegree = 32)
    (e : A2 * (h ^ 2) ^ 256 + A1 * h ^ 256 + C0 = W * p ^ 256)
    (ea2 : residue 256 i A2 = Polynomial.X ^ i * a2 ^ 256)
    (ea1 : residue 256 i A1 = Polynomial.X ^ i * a1 ^ 256)
    (ec0 : residue 256 i C0 = Polynomial.X ^ i * c0 ^ 256)
    (ew : residue 256 i W = Polynomial.X ^ i * w ^ 256)
    (da1 : 256 * a1.natDegree <= A1.natDegree)
    (dc0 : 256 * c0.natDegree <= C0.natDegree)
    (dw : 256 * w.natDegree <= W.natDegree) :
    a2 * h ^ 2 + a1 * h + c0 = w * p /\
    w ^ 256 * A2 = W * a2 ^ 256 /\
    w ^ 256 * A1 = W * a1 ^ 256 /\
    w ^ 256 * C0 = W * c0 ^ 256 := by
  have sm := congrArg (residue 256 i) e
  rw [residue_add, residue_add, uAeQ, uAeQ, uAeQ,
    ea2, ea1, ec0, ew, mul_assoc, mul_assoc, mul_assoc, <- mul_add, <- mul_add] at sm
  have s := mul_left_cancel₀ (pow_ne_zero i (X_ne_zero (R := F))) sm
  have r : a2 * h ^ 2 + a1 * h + c0 = w * p := by
    have pe : (a2 * h ^ 2 + a1 * h + c0) ^ (2 ^ 8) = (w * p) ^ (2 ^ 8) := by
      rw [add_pow_char_pow _ _ 2, add_pow_char_pow _ _ 2, mul_pow, mul_pow, mul_pow]
      exact s
    have z : (a2 * h ^ 2 + a1 * h + c0 - w * p) ^ (2 ^ 8) = 0 := by
      rw [sub_pow_char_pow _ _ 8, pe, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero z)
  have id : (w ^ 256 * A2 - W * a2 ^ 256) * (h ^ 2) ^ 256 +
      (w ^ 256 * A1 - W * a1 ^ 256) * h ^ 256 +
      (w ^ 256 * C0 - W * c0 ^ 256) = 0 := by
    linear_combination w ^ 256 * e - W * s
  have hn : h ≠ 0 := by intro zz; rw [zz, natDegree_zero] at dh; omega
  have dmid : ((w ^ 256 * A1 - W * a1 ^ 256) * h ^ 256).natDegree <= 16067 := by
    apply natDegree_mul_le.trans
    rw [natDegree_pow, dh]
    have d1 : (w ^ 256 * A1 - W * a1 ^ 256).natDegree <= 7875 := by
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · apply natDegree_mul_le.trans; rw [natDegree_pow]; omega
      · apply natDegree_mul_le.trans; rw [natDegree_pow]; omega
    omega
  have dlo : (w ^ 256 * C0 - W * c0 ^ 256).natDegree <= 8135 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans; rw [natDegree_pow]; omega
    · apply natDegree_mul_le.trans; rw [natDegree_pow]; omega
  have t2 : w ^ 256 * A2 = W * a2 ^ 256 := by
    by_contra hne
    have top : 16384 <= ((w ^ 256 * A2 - W * a2 ^ 256) * (h ^ 2) ^ 256).natDegree := by
      rw [natDegree_mul (sub_ne_zero.mpr hne) (pow_ne_zero _ (pow_ne_zero _ hn)),
        natDegree_pow, natDegree_pow, dh]
      omega
    have eq1 : (w ^ 256 * A2 - W * a2 ^ 256) * (h ^ 2) ^ 256 =
        -((w ^ 256 * A1 - W * a1 ^ 256) * h ^ 256 + (w ^ 256 * C0 - W * c0 ^ 256)) := by
      linear_combination id
    rw [eq1, natDegree_neg] at top
    have ub := (natDegree_add_le _ _).trans (max_le dmid (dlo.trans (by decide)))
    omega
  rw [t2, sub_self, zero_mul, zero_add] at id
  have t1 : w ^ 256 * A1 = W * a1 ^ 256 := by
    by_contra hne
    have top : 8192 <= ((w ^ 256 * A1 - W * a1 ^ 256) * h ^ 256).natDegree := by
      rw [natDegree_mul (sub_ne_zero.mpr hne) (pow_ne_zero _ hn), natDegree_pow, dh]
      omega
    have eq1 : (w ^ 256 * A1 - W * a1 ^ 256) * h ^ 256 = -(w ^ 256 * C0 - W * c0 ^ 256) := by
      linear_combination id
    rw [eq1, natDegree_neg] at top
    omega
  rw [t1, sub_self, zero_mul, zero_add] at id
  exact ⟨r, t2, t1, sub_eq_zero.mp id⟩
theorem uDAU [PerfectRing F 2] (η : BF64 →+* F)
    {A2 A1 A0 B2 B1 B0 W p e U : F[X]}
    (dA2 : A2.natDegree <= 670) (dA1 : A1.natDegree <= 670) (dA0 : A0.natDegree <= 670)
    (dB2 : B2.natDegree <= 670) (dB1 : B1.natDegree <= 670) (dB0 : B0.natDegree <= 670)
    (lo : 9984 <= U.natDegree) (wn : W ≠ 0) (en : e ≠ 0)
    (e1 : A2 * (linear η high6) ^ 2 + A1 * linear η high6 + A0 = W * e ^ 256)
    (e2 : B2 * (linear η high6) ^ 2 + B1 * linear η high6 + B0 = W * U)
    (eu : U = linear η low6 * e ^ 256 + p ^ 256)
    (mix : B2 * p ^ 2 + B1 * e * p + B0 * e ^ 2 = 0) : False := by
  have un : U ≠ 0 := by intro zu; rw [zu, natDegree_zero] at lo; omega
  have dHi : (linear η high6).natDegree <= 8192 := ujC η high6 13 (by decide)
  have dW : W.natDegree <= 7070 := by
    have dl : (B2 * (linear η high6) ^ 2 + B1 * linear η high6 + B0).natDegree <= 17054 := by
      apply (natDegree_add_le _ _).trans
      refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (by omega)
      · exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
      · exact natDegree_mul_le.trans (by omega)
    rw [e2, natDegree_mul wn un] at dl
    omega
  let y := linear η base61
  let h := linear η top61
  let l := linear η low6
  have dy : y.natDegree <= 128 := ujC η base61 7 (by decide)
  have dh : h.natDegree = 32 := udv η top61 5 (by decide) (by decide +kernel)
  have dl : l.natDegree <= 128 := ujC η low6 7 (by decide)
  have h2F : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  have hHi2 : (linear η high6) ^ 2 = y ^ 2 + (h ^ 2) ^ 256 := by
    rw [uAmN η, add_pow_char]; ring
  let C0 := A0 + A1 * y + A2 * y ^ 2
  let B2' := B2 + l * A2
  let B1' := B1 + l * A1
  let D0 := B0 + l * A0 + B1' * y + B2' * y ^ 2
  have dC0 : C0.natDegree <= 926 := by
    apply (natDegree_add_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le (by omega) ?_)) ?_
    · exact natDegree_mul_le.trans (by omega)
    · exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
  have dB2' : B2'.natDegree <= 798 :=
    (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
  have dB1' : B1'.natDegree <= 798 :=
    (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
  have dD0 : D0.natDegree <= 1054 := by
    apply (natDegree_add_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
    · exact (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
    · exact natDegree_mul_le.trans (by omega)
    · exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
  have eq1 : A2 * (h ^ 2) ^ 256 + A1 * h ^ 256 + C0 = W * e ^ 256 := by
    rw [hHi2, uAmN η] at e1
    unfold C0; change A2 * (y ^ 2 + (h ^ 2) ^ 256) + A1 * (y + h ^ 256) + A0 = W * e ^ 256 at e1
    linear_combination e1
  have eq2 : B2' * (h ^ 2) ^ 256 + B1' * h ^ 256 + D0 = W * p ^ 256 := by
    rw [hHi2, uAmN η, eu] at e2
    change B2 * (y ^ 2 + (h ^ 2) ^ 256) + B1 * (y + h ^ 256) + B0 = W * (l * e ^ 256 + p ^ 256) at e2
    unfold B2' B1' D0
    linear_combination e2 + l * eq1 + (l * W * e ^ 256) * h2F
  by_cases hA : A2 = 0 /\ A1 = 0
  ·
    obtain ⟨hA2, hA1⟩ := hA
    rw [hA2, hA1, zero_mul, zero_mul, zero_add, zero_add] at e1
    have hA0n : A0 ≠ 0 := by
      intro z; rw [z] at e1
      exact mul_ne_zero wn (pow_ne_zero 256 en) e1.symm
    let i := A0.natDegree % 256
    obtain ⟨c0, ec0, dc0⟩ := uxG i A0
    obtain ⟨b2, eb2, db2⟩ := uxG i B2
    obtain ⟨b1, eb1, db1⟩ := uxG i B1
    obtain ⟨d0, ed0, dd0⟩ := uxG i D0
    obtain ⟨w, ew, dw⟩ := uxG i W
    have hc0n : c0 ≠ 0 := by
      intro z
      have top : A0.coeff A0.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hA0n
      have eqc : (residue 256 i A0).coeff A0.natDegree = A0.coeff A0.natDegree := by
        rw [coeff_residue, ite_eq_left rfl]
      rw [ec0, z, zero_pow (by decide : (256 : ℕ) ≠ 0), mul_zero, coeff_zero] at eqc
      exact top eqc.symm
    have eq1' : (0 : F[X]) * (h ^ 2) ^ 256 + 0 * h ^ 256 + A0 = W * e ^ 256 := by simpa using e1
    have hres0 : residue 256 i 0 = Polynomial.X ^ i * (0 : F[X]) ^ 256 := by
      ext n; simp [coeff_residue]
    obtain ⟨x1, _, _, x4⟩ := uAXY (by simp) (by omega) (by omega) dh eq1'
      hres0 hres0 ec0 ew (by simp) dc0 dw
    have hB2' : B2' = B2 := by simp [B2', hA2]
    have hB1' : B1' = B1 := by simp [B1', hA1]
    rw [hB2', hB1'] at eq2
    obtain ⟨y1, y2, y3, y4⟩ := uAXY (by omega) (by omega) (by omega) dh eq2
      eb2 eb1 ed0 ew db1 dd0 dw
    have hwe : c0 = w * e := by simpa using x1
    have hD0_eq : D0 = B0 + l * A0 + B1 * y + B2 * y ^ 2 := by simp [D0, hB1', hB2']
    have dD0' : D0.natDegree <= 926 := by
      rw [hD0_eq]
      apply (natDegree_add_le _ _).trans
      refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
      · exact (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
      · exact natDegree_mul_le.trans (by omega)
      · exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
    have hrel :
        b2 ^ 256 * (b2 * h ^ 2 + b1 * h + d0 + y * c0) ^ 2 +
        b1 ^ 256 * c0 * (b2 * h ^ 2 + b1 * h + d0 + y * c0) +
        (d0 ^ 256 + l * c0 ^ 256) * c0 ^ 2 = 0 := by
      have hsq : (b2 * h ^ 2 + b1 * h + d0 + y * c0) ^ 2 = w ^ 2 * (p ^ 2 + y ^ 2 * e ^ 2) := by
        rw [y1, hwe, add_pow_char]; ring
      have hce : c0 * (b2 * h ^ 2 + b1 * h + d0 + y * c0) = w ^ 2 * (e * p + y * e ^ 2) := by
        rw [y1, hwe]; ring
      have hc2 : c0 ^ 2 = w ^ 2 * e ^ 2 := by rw [hwe]; ring
      rw [hsq, mul_assoc (b1 ^ 256), hce, hc2]
      apply mul_left_cancel₀ wn
      linear_combination w ^ 2 * w ^ 256 * mix
        - w ^ 2 * (p ^ 2 + y ^ 2 * e ^ 2) * y2
        - w ^ 2 * (e * p + y * e ^ 2) * y3
        - w ^ 2 * e ^ 2 * y4
        - w ^ 2 * l * e ^ 2 * x4
        + w ^ 2 * e ^ 2 * w ^ 256 * hD0_eq
        + (w ^ 2 * w ^ 256 * (B2 * y ^ 2 * e ^ 2 + B1 * y * e ^ 2 + l * A0 * e ^ 2)) * h2F
    exact uBSv η (by omega) (by omega) (by omega) (by omega) hc0n hrel
  ·
    let T := if A2 = 0 then A1 else A2
    have hTn : T ≠ 0 := by unfold T; split <;> tauto
    let i := T.natDegree % 256
    obtain ⟨a2, ea2, da2⟩ := uxG i A2
    obtain ⟨a1, ea1, da1⟩ := uxG i A1
    obtain ⟨c0, ec0, dc0⟩ := uxG i C0
    obtain ⟨b2, eb2, db2⟩ := uxG i B2'
    obtain ⟨b1, eb1, db1⟩ := uxG i B1'
    obtain ⟨d0, ed0, dd0⟩ := uxG i D0
    obtain ⟨w, ew, dw⟩ := uxG i W
    have hnz : a2 ≠ 0 \/ a1 ≠ 0 := by
      by_contra! z
      have top : T.coeff T.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hTn
      have eqc : (residue 256 i T).coeff T.natDegree = T.coeff T.natDegree := by
        rw [coeff_residue, ite_eq_left rfl]
      have tr : residue 256 i T = 0 := by
        unfold T; split
        · rw [ea1, z.2, zero_pow (by decide : (256 : ℕ) ≠ 0), mul_zero]
        · rw [ea2, z.1, zero_pow (by decide : (256 : ℕ) ≠ 0), mul_zero]
      rw [tr, coeff_zero] at eqc
      exact top eqc.symm
    obtain ⟨x1, x2, x3, x4⟩ := uAXY (by omega) (by omega) (by omega) dh eq1
      ea2 ea1 ec0 ew da1 dc0 dw
    obtain ⟨y1, y2, y3, y4⟩ := uAXY (by omega) (by omega) (by omega) dh eq2
      eb2 eb1 ed0 ew db1 dd0 dw
    have hrel :
        (b2 ^ 256 + l * a2 ^ 256) * ((b2 * h ^ 2 + b1 * h + d0) + y * (a2 * h ^ 2 + a1 * h + c0)) ^ 2 +
        (b1 ^ 256 + l * a1 ^ 256) * (a2 * h ^ 2 + a1 * h + c0) *
          ((b2 * h ^ 2 + b1 * h + d0) + y * (a2 * h ^ 2 + a1 * h + c0)) +
        (d0 ^ 256 + l * c0 ^ 256) * (a2 * h ^ 2 + a1 * h + c0) ^ 2 = 0 := by
      rw [x1, y1]
      apply mul_left_cancel₀ wn
      have hsq : (w * p + y * (w * e)) ^ 2 = w ^ 2 * p ^ 2 + y ^ 2 * w ^ 2 * e ^ 2 := by
        rw [add_pow_char]; ring
      rw [hsq]
      linear_combination w ^ 2 * w ^ 256 * mix
        - w ^ 2 * (p ^ 2 + y ^ 2 * e ^ 2) * (y2 + l * x2)
        - w ^ 2 * (e * p + y * e ^ 2) * (y3 + l * x3)
        - w ^ 2 * e ^ 2 * (y4 + l * x4)
        + (w ^ 2 * w ^ 256 * (B2 * y ^ 2 * e ^ 2 + B1 * y * e ^ 2 +
            l * A2 * p ^ 2 + 2 * l * A2 * y ^ 2 * e ^ 2 +
            l * A1 * e * p + 2 * l * A1 * y * e ^ 2 + l * A0 * e ^ 2)) * h2F
    exact uCIN η (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hnz hrel
variable {S : Source F} {p : F[X]} (η : BF64 →+* F)
local notation "Hi" => linear η high6
local notation "Lo" => linear η low6
attribute [local irreducible] linear
private theorem mix61 (f : Frame S 256 8192 Hi Lo p)
    (de : S.e.natDegree <= 67) (dp : p.natDegree <= 67) (lo : 9984 <= S.U.natDegree)
    (no : ¬ Cut S ((16384 + S.U.natDegree + 10 * (S.U.natDegree / 256)) / 5))
    {B2 B1 B0 W : F[X]} (dB2 : B2.natDegree <= 670) (dB1 : B1.natDegree <= 670) (dB0 : B0.natDegree <= 670)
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
private theorem uCY8 [PerfectRing F 2] (f : Frame S 256 8192 Hi Lo p)
    (lo : 9984 <= S.U.natDegree) (de : S.e.natDegree <= 67) (dp : p.natDegree <= 67)
    (no : ¬ Cut S ((16384 + S.U.natDegree + 10 * (S.U.natDegree / 256)) / 5))
    {A2 A1 A0 B2 B1 B0 : F[X]}
    (dA2 : A2.natDegree <= 670) (dA1 : A1.natDegree <= 670) (dA0 : A0.natDegree <= 670)
    (dB2 : B2.natDegree <= 670) (dB1 : B1.natDegree <= 670) (dB0 : B0.natDegree <= 670)
    (eq : (A2 * Hi ^ 2 + A1 * Hi + A0) * S.U = (B2 * Hi ^ 2 + B1 * Hi + B0) * S.e ^ S.ℓ) :
    A2 = 0 /\ A1 = 0 /\ A0 = 0 /\ B2 = 0 /\ B1 = 0 /\ B0 = 0 := by
  have ex : S.e ^ S.ℓ ∣ A2 * Hi ^ 2 + A1 * Hi + A0 :=
    f.redU.symm.dvd_of_dvd_mul_right ⟨B2 * Hi ^ 2 + B1 * Hi + B0, by rw [eq, mul_comm]⟩
  obtain ⟨W, hw⟩ := ex
  rw [mul_comm (S.e ^ S.ℓ)] at hw
  have hx : B2 * Hi ^ 2 + B1 * Hi + B0 = W * S.U := by
    apply mul_right_cancel₀ (pow_ne_zero S.ℓ f.en)
    rw [<- eq, hw]; ring
  have dh : (Hi).natDegree = 8192 := udv η high6 13 unA.1 unA.2
  have nh : Hi ≠ 0 := by intro z; rw [z, natDegree_zero] at dh; omega
  by_cases wn : W = 0
  · have low (a2 a1 a0 : F[X]) (d2 : a2.natDegree <= 670) (d1 : a1.natDegree <= 670) (d0 : a0.natDegree <= 670)
        (he : a2 * Hi ^ 2 + a1 * Hi + a0 = 0) : a2 = 0 /\ a1 = 0 /\ a0 = 0 := by
      have ha2 : a2 = 0 := by
        by_contra nz
        have top : 16384 <= (a2 * Hi ^ 2).natDegree := by
          rw [natDegree_mul nz (pow_ne_zero 2 nh), natDegree_pow, dh]; omega
        have rest : (a1 * Hi + a0).natDegree <= 8862 :=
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
  exact False.elim (uDAU η dA2 dA1 dA0 dB2 dB1 dB0 lo wn f.en hw hx
    (by rw [f.eu, f.len]) (mix61 η f de dp lo no dB2 dB1 dB0 hx))
theorem uBCB [PerfectRing F 2] (f : Frame S 256 8192 Hi Lo p)
    (lo : 9984 <= S.U.natDegree) (hi : S.U.natDegree <= 17152) :
    Cut S ((16384 + S.U.natDegree + 10 * (S.U.natDegree / 256)) / 5) := by
  let c := S.U.natDegree / 256
  have t := f.top
  have cm : c <= 67 := by unfold c; omega
  have dc : max S.e.natDegree p.natDegree <= c := by unfold c;omega
  have de : S.e.natDegree <= 67 := by omega
  have dp : p.natDegree <= 67 := by omega
  have dh : (Hi).natDegree = 8192 := udv η high6 13 unA.1 unA.2
  have ax := f.u4e dh (by decide) c dc
  by_contra no
  obtain ⟨_, _, pu, pv⟩ := f.pack le_rfl
  let B (z : Fin 3 × Bool × Fin (10*c+1)) : F[X] :=
    Hi ^ z.1.val * pick S.U (S.e ^ S.ℓ) z.2.1 * Polynomial.X ^ z.2.2.val
  have pk (z) : Packed S 2 S.ℓ (2 * c + 10*c) (B z) := by
    have p1 : Packed S 2 0 (2 * c) (Hi ^ z.1.val) := by
      have q := (ax.1.pow (2 - z.1.val)).mul (ax.2.pow z.1.val)
      have hz : z.1.val <= 2 := by omega
      rw [one_pow, one_mul, mul_one, mul_one, mul_zero, mul_zero, zero_add,
        <- add_mul, Nat.sub_add_cancel hz] at q
      exact q
    have b : Packed S 0 S.ℓ 0 (pick S.U (S.e ^ S.ℓ) z.2.1) := by unfold pick; split; exact pu; exact pv
    simpa [B] using ((p1.mul b).shift z.2.2.val).raise (by omega)
  have top (z) : (B z).natDegree <= 16384 + S.U.natDegree + 10*c := by
    apply natDegree_mul_le.trans
    apply Nat.add_le_add
    · apply natDegree_mul_le.trans
      refine Nat.add_le_add ?_ ?_
      · rw [natDegree_pow, dh]; have := z.1.isLt; omega
      · unfold pick; split
        · exact le_rfl
        · rw [natDegree_pow, f.len]; omega
    · rw [natDegree_X_pow]; have := z.2.2.isLt; omega
  have ind (w : Fin 3 × Bool × Fin (10*c+1) -> F) (hn : w ≠ 0) : (∑ z, C (w z) * B z) ≠ 0 := by
    let r (i : Fin 3) (j : Bool) : F[X] := row (fun t => w (i, j, t))
    have eq : (∑ z, C (w z) * B z) =
        (r 2 true * Hi ^ 2 + r 1 true * Hi + r 0 true) * S.U +
        (r 2 false * Hi ^ 2 + r 1 false * Hi + r 0 false) * S.e ^ S.ℓ := by
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three, Fintype.sum_prod_type, Fintype.sum_bool]
      have mk (i : Fin 3) (j : Bool) :
          (∑ t : Fin (10*c+1), C (w (i, j, t)) * B (i, j, t)) =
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
    have rd (i : Fin 3) (j : Bool) : (r i j).natDegree <= 670 := (row_deg _).trans (by omega)
    have h2F : (2 : F[X]) = 0 := CharTwo.two_eq_zero
    obtain ⟨a2, a1, a0, b2, b1, b0⟩ := uCY8 η f lo de dp no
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
  have count : (2 * c + 10*c + 1) * 5 < Fintype.card (Fin 3 × Bool × Fin (10*c+1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  obtain ⟨q, hq, dq, cut⟩ := interpolateWith S B 2 S.ℓ (2 * c + 10*c) 5 _ pk top ind
    (by rw [f.len]; decide) count
  exact no ⟨5, by decide, q, hq, by unfold c at *;omega, cut⟩
end StratumAndPrice61
end uADQ
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
end
section
namespace ProximityPrize.SubmissionBinaryLower.ut2
end ProximityPrize.SubmissionBinaryLower.ut2
section
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ubi ubw ucF ucK
open scoped Classical BigOperators
set_option maxHeartbeats 1700000
local notation (priority := high) "X" => Polynomial.X
local notation "PP" R => Polynomial (Polynomial R)
section General
variable {R F:Type*} [CommRing R] [IsDomain R]
 [Field F] [CharP F 2] [Algebra R F] [IsFractionRing R F]
private noncomputable abbrev loc:R→+*F:=algebraMap R F
theorem factor_cap (r:F) (P:PP R) (lin:P.natDegree=1)
  (f0:(P.coeff 0).natDegree<=5) (f1:(P.coeff 1).natDegree=4)
  (cancel:loc ((P.coeff 0).coeff 5)+r*loc ((P.coeff 1).coeff 4)=0):
  (changedOrdinate r P).natDegree=4:=by
 have inject:=IsFractionRing.injective R F
 let Q:=shift r (baseChange (F:=F) P)
 have eqQ:Q=C ((P.coeff 0).map loc+C r*X*(P.coeff 1).map loc)+
   C ((P.coeff 1).map loc)*X:=by
  have shape:baseChange (F:=F) P=C ((P.coeff 0).map loc)+C ((P.coeff 1).map loc)*X:=by
   have sl:(baseChange (F:=F) P).natDegree=1:=(uASA (F:=F) P).trans lin
   apply Polynomial.ext
   intro k
   rcases k with _|(_|k)
   ·rw[baseCoeff]
    simp[coeff_mul_X]
   ·rw[baseCoeff]
    simp[coeff_mul_X]
   ·rw[coeff_eq_zero_of_natDegree_lt (by omega:(baseChange (F:=F) P).natDegree< k+2)]
    simp[coeff_mul_X]
  change taylor (C r*X) (baseChange (F:=F) P)=_
  rw[shape]
  simp[taylor_mul,mul_add,C_mul,add_comm,add_left_comm]<;>ring
 have q0:Q.coeff 0=(P.coeff 0).map loc+C r*X*(P.coeff 1).map loc:=by
  rw[eqQ]
  simp[coeff_mul_X]
 have q1:Q.coeff 1=(P.coeff 1).map loc:=by
  rw[eqQ]
  simp[coeff_mul_X]
 have sl:Q.natDegree=1:=by
  change (taylor (C r*X) (baseChange (F:=F) P)).natDegree=1
  rw[natDegree_taylor,uASA,lin]
 have eq1:(Q.coeff 1).natDegree=4:=by
  rw[q1,natDegree_map_eq_of_injective inject,f1]
 have h0:(Q.coeff 0).natDegree<=4:=by
  rw[q0]
  have bd:((P.coeff 0).map loc+C r*X*(P.coeff 1).map loc).natDegree<=5:=by
   apply (natDegree_add_le _ _).trans
   apply max_le (natDegree_map_le.trans f0)
   rw[mul_assoc]
   apply (natDegree_C_mul_le _ _).trans
   exact natDegree_mul_le.trans (Nat.add_le_add natDegree_X_le (natDegree_map_le.trans f1.le))
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j jh
  by_cases e:j=5
  ·subst j
   rw[coeff_add,coeff_map,mul_assoc,coeff_C_mul,show (5:ℕ)=4+1 by decide,coeff_X_mul,coeff_map]
   exact cancel
  ·exact coeff_eq_zero_of_natDegree_lt (bd.trans_lt (by omega))
 apply Nat.le_antisymm
 ·apply (u97 r P 4).mpr
  intro k
  change (Q.coeff k).natDegree<=4
  rcases k with _|(_|k)
  ·exact h0
  ·exact eq1.le
  ·rw[coeff_eq_zero_of_natDegree_lt (by omega),natDegree_zero]
   decide
 ·have le:=(u97 r P _).mp le_rfl 1
  change (Q.coeff 1).natDegree<=_ at le
  simpa only [eq1] using le
end General
section Native
variable {K:Type*} [Field K] [CharP K 2]
theorem uAsK (F:ContactPoly (Polynomial K)) (linear:F.natDegree<=1)
  (inv:contactDeriv F=0):
  (F.coeff 1).derivative=0/\(F.coeff 0).derivative=dXPoly (F.coeff 1):=by
 have one:=congrArg (fun f:ContactPoly (Polynomial K)=> f.coeff 1) inv
 have two:=congrArg (fun f:ContactPoly (Polynomial K)=> f.coeff 2) inv
 rw[uhv,coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega:F.natDegree<2)] at two
 have hz:(F.coeff 1).derivative=0:=by
  simpa [ubi.dXBi] using two
 refine ⟨hz,?_⟩
 rw[uhv,coeff_zero] at one
 have same:dXBi (F.coeff 1)=dXPoly (F.coeff 1):=by
  ext j
  rw[coeff_dXBi,coeff_dXPoly]
 simp only[one_ne_zero,if_false,Nat.sub_self,same] at one
 have neg_two (p:BiPoly (Polynomial K)): -p=p:=by
  apply neg_eq_iff_add_eq_zero.mpr
  rw[<-two_mul]
  have hz:(2:BiPoly (Polynomial K))=0:=CharP.cast_eq_zero (BiPoly (Polynomial K)) 2
  rw[hz,zero_mul]
 calc
  (F.coeff 0).derivative = -dXPoly (F.coeff 1):=by linear_combination one
  _=dXPoly (F.coeff 1):=neg_two _
theorem uAsM (P:ContactPoly (Polynomial K)) (sl:P.natDegree<=1)
  (inv:contactDeriv P=0):(P.coeff 0).coeff 5=((P.coeff 1).coeff 4).derivative:=by
 have e:=congrArg (fun p:BiPoly (Polynomial K)=> p.coeff 4) (uAsK P sl inv).2
 rw[coeff_derivative,coeff_dXPoly] at e
 have five:(5:(Polynomial K)[X])=1:=by
  have z:(2:(Polynomial K)[X])=0:=CharTwo.two_eq_zero
  linear_combination 2*z
 norm_num at e
 rw[five,mul_one] at e
 exact e
end Native
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ubi ubw ucK
open scoped Classical
set_option maxHeartbeats 1600000
local notation "R" K => Polynomial (Polynomial K)
local notation "CP" K => ContactPoly (Polynomial K)
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def shearRatio (d:R K):FractionRing (R K):=
 algebraMap (R K) (FractionRing (R K)) d.derivative /
 algebraMap (R K) (FractionRing (R K)) d
def IsReduced (a d:R K):Prop:=
 d≠0/\(line d d.derivative).IsPrimitive /\
  ∃ g:R K,g≠0/\a=g*d/\a.derivative=g*d.derivative
theorem ue6 (P:CP K) (q w:ℕ)
  (sl:P.natDegree=1) (inv:contactDeriv P=0)
  (f0:(P.coeff 0).natDegree<=5) (f1:(P.coeff 1).natDegree=4)
  (d:R K) (reduced:IsReduced ((P.coeff 1).coeff 4) d):
  (changedOrdinate (shearRatio d) P).natDegree=4 /\
   d.natDegree+4*w+(w-1)<= wdeg w P/\seedDegree d+5*q<= mixed q P:=by
 let a:=(P.coeff 1).coeff 4
 have an:a≠0:=by
  change (P.coeff 1).coeff 4≠0
  rw[<-f1,coeff_natDegree]
  apply leadingCoeff_ne_zero.mpr
  intro z
  rw[z,natDegree_zero] at f1
  contradiction
 obtain ⟨dn,_,g,gn,ad,ae⟩:=reduced
 change a=g*d at ad
 change a.derivative=g*d.derivative at ae
 refine ⟨?_,?_,?_⟩
 ·let i:=algebraMap (R K) (FractionRing (R K))
  have di:i d≠0:=fun h=> dn ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
  have c:i a.derivative=(shearRatio d)*i a:=by
   change i a.derivative=(i d.derivative/i d)*i a
   rw[ae,ad,map_mul,map_mul]
   field_simp[di]
  apply factor_cap _ _ sl f0 f1
  rw[uAsM P sl.le inv]
  change i a.derivative+shearRatio d*i a=0
  rw[<-c]
  exact CharTwo.add_self_eq_zero _
 ·have z:a.coeff a.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr an
  have wt:=(ug4 w _ P).mp le_rfl 1 4 a.natDegree z
  have da:d.natDegree<= a.natDegree:=natDegree_le_of_dvd ⟨g,ad.trans (mul_comm _ _)⟩ an
  omega
 ·have low:5*q<= mixed q P:=u8I q P f1
  have bd:seedDegree a<= mixed q P-5*q:=by
   apply (uur _ _).mpr
   intro i
   by_cases e:a.coeff i=0
   ·simp[e]
   ·have v:=(ujW q _ P).mp le_rfl 1 4 i e
    change (a.coeff i).natDegree+q*(4+1)<= mixed q P at v
    omega
  rw[ad,uAWx gn dn] at bd
  omega
end ProximityPrize.SubmissionBinaryLower.udR
end
namespace ProximityPrize.SubmissionBinaryLower.uBQz
open Polynomial ubl ubY
open ucn
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 600000
set_option maxRecDepth 2500
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
end ProximityPrize.SubmissionBinaryLower.uBQz
section
namespace ProximityPrize.SubmissionBinaryLower.ujV
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ucq ucn ubw ucz ucZ
open udR
open ubx (A linePow)
open ucV
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "R" => Polynomial K
local notation (priority := high) "X" => Polynomial.X
def ZeroMiddle {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Prop:=
 (f.F.coeff 1).coeff 2=0
end ProximityPrize.SubmissionBinaryLower.ujV
end
section
namespace ProximityPrize.SubmissionBinaryLower.ujV
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ucq ucn ubw ucz ucZ
open ubY ubY.ubN
open ukB (usp u1H)
open ukA (uep)
open ubx (A linePow udz)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def uAHl {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q)
  (lo:5242874<= f.WF) (hi:f.WF<=5872020)
  (z:K) (P:K[X]) (Az:Finset I)
  (deg:P.natDegree<= wY) (many:A<= Az.card)
  (fit: ∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (van:evalContact (ubu f.F z) P=0)
  (quart:(uep (f.F.coeff 1) z).natDegree=4)
  (res:resultant (uep (f.F.coeff 0) z) (uep (f.F.coeff 1) z) 5 4≠0):
  {D:ubN // D.W_F=f.WF/\D.k=f.k/\D.f1=uep (f.F.coeff 1) z/\D.P=P/\D.Az=Az}:=by
 let fc (e:KerDIdx wY f.WF 1):=(f.fc e).eval z
 have eq:ubu f.F z=∑ e,cC (fc e)*ucS e.1:=by
  rw[f.eq,usp]
 have coeff (j:ℕ):(∑ e,cC (fc e)*ucS e.1).coeff j=uep (f.F.coeff j) z:=by
  rw[<-eq]
  simp only[ubu,uep,coeff_map,Polynomial.coe_mapRingHom]
 let D:ubN:={
  W_F:=f.WF
  hWF_lo:=by have hw:wY=1048575:=rfl;omega
  hWF_hi:=by have hw:wY=1048575:=rfl;omega
  f_coord:=fc
  y:=fun i=> u₀ i+z^q*u₁ i
  k:=f.k
  hvan:=fun i=> by
   have h:=u1H (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc z (f.ord i)
   simpa only [udz] using h
  P:=P
  hPdeg:=deg
  Az:=Az
  hAz_card:=many
  hagree:=fit
  hFvan:=by rw[<-eq];exact van
  hf1_deg:=by rw[coeff];exact quart
  hRes_ne:=by rw[coeff 0,coeff 1];exact res }
 refine ⟨D,rfl,rfl,?_,rfl,rfl⟩
 unfold ubN.f1 ubN.F
 exact coeff 1
end ProximityPrize.SubmissionBinaryLower.ujV
end
namespace ProximityPrize.SubmissionBinaryLower.uzq
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
section
open ubi ucq ubw ucz ucZ
open ubx (A linePow)
open ucV
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "R" => Polynomial K
local notation (priority := high) "X" => Polynomial.X
end
section
open ubi ubw ucq ubY ucZ
open ubx (A linePow)
open ubY.ubN
open uu6 (fits)
open ukB (u1H usp)
open udD (cLiftZ umT)
open ukA (uep)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private lemma uAUT {L:Type*} [Field L] [DecidableEq L]
  {a b:L[X]} (h: ∀ d:L[X],d∣a->d∣b->IsUnit d):IsCoprime a b:=by
 have hu:=h (EuclideanDomain.gcd a b) (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b)
 obtain ⟨u,hu'⟩:=hu
 have hbez:=EuclideanDomain.gcd_eq_gcd_ab a b
 rw[<- hu'] at hbez
 refine ⟨EuclideanDomain.gcdA a b*(u⁻¹:L[X]ˣ),EuclideanDomain.gcdB a b*(u⁻¹:L[X]ˣ), ?_⟩
 calc
  EuclideanDomain.gcdA a b * ↑u⁻¹*a+EuclideanDomain.gcdB a b * ↑u⁻¹*b
   = (a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b) * ↑u⁻¹:=by ring
  _=↑u * ↑u⁻¹:=by rw[<- hbez]
  _=1:=Units.mul_inv u
theorem uAng (D:ubN)
  (load:2*D.W_F-6*wY+2 < ∑ i∈D.Az,2*D.k i)
  {c b:K[X]} (hne:c≠0\/b≠0)
  (hcop: ∀ d:K[X],d∣c->d∣b->IsUnit d)
  (hsyz: ∀ j:Fin 3,c*D.Cj j+b*D.Bj j=0):False:=by
 have hcb_cop:IsCoprime c b:=uAUT hcop
 have hK: ∀ j:Fin 3,∃ aux:K[X],D.Cj j=b*aux/\D.Bj j=c*aux:=by
  intro j
  have heq:c*D.Cj j=b*D.Bj j:=by
   have h:=hsyz j
   have hadd:=congrArg (·+b*D.Bj j) h
   have hc:=CharTwo.add_self_eq_zero (b*D.Bj j)
   linear_combination hadd-hc
  by_cases hb0:b=0
  ·subst hb0
   have hc0:c≠0:=hne.resolve_right (by simp)
   rw[zero_mul] at heq
   have hC0:D.Cj j=0:=(mul_eq_zero.mp heq).resolve_left hc0
   have hc_u:IsUnit c:=hcop c dvd_rfl (dvd_zero c)
   obtain ⟨u,rfl⟩:=hc_u
   exact ⟨(u⁻¹:K[X]ˣ)*D.Bj j,by rw[hC0,zero_mul],by rw[<- mul_assoc,Units.mul_inv,one_mul]⟩
  ·have hb_dvd:b∣D.Cj j:=hcb_cop.symm.dvd_of_dvd_mul_left ⟨D.Bj j,heq⟩
   rcases hb_dvd with ⟨aux,hK⟩
   refine ⟨aux,hK, ?_⟩
   apply mul_left_cancel₀ hb0
   rw[<- heq,hK];ring
 let Kj:Fin 3->K[X]:=fun j=> Classical.choose (hK j)
 have hKj: ∀ j:Fin 3,D.Cj j=b*Kj j/\D.Bj j=c*Kj j:=fun j=> Classical.choose_spec (hK j)
 let R:K[X]:=b.comp (X^2)+X*c.comp (X^2)
 have hR_ne:R≠0:=by
  intro h0;rcases (uCBH b c).mp h0 with ⟨rfl,rfl⟩
  exact hne.elim (fun h=> h rfl) (fun h=> h rfl)
 have hgj_eq: ∀ j:Fin 3,D.gj j=R*(Kj j).comp (X^2):=by
  intro j;unfold gj R
  rw[(hKj j).1,(hKj j).2,mul_comp,mul_comp];ring
 have hR_deg:R.natDegree<=D.W_F+1-5*wY:=by
  have hg2:D.gj 2=R*(Kj 2).comp (X^2):=hgj_eq 2
  have hK2_ne:(Kj 2).comp (X^2)≠0:=by
   intro h0;rw[h0,mul_zero] at hg2;exact D.ucc hg2
  have hle:R.natDegree<=(D.gj 2).natDegree:=by
   rw[hg2,natDegree_mul hR_ne hK2_ne];omega
  exact hle.trans (D.uh3 2)
 let S:K[X]:= ∑ j:Fin 3,sqrtPoly (Kj j)*D.P^j.val
 have hRS_sq:R*D.f1.eval D.P=(R*S)^2:=by
  have hf1_eq:D.f1.eval D.P=R*S^2:=by
   have hev_sum:D.f1.eval D.P = ∑ j:Fin 3,(C (D.gj j)*X^(2*j.val)).eval D.P:=by
    rw[D.umE];exact map_sum (Polynomial.evalRingHom D.P) _ _
   rw[hev_sum]
   have hS2:S^2 = ∑ j:Fin 3,(Kj j).comp (X^2)*D.P^(2*j.val):=by
    dsimp only[S]
    have h2p:(2:K[X])=0:=CharTwo.two_eq_zero
    have hfr: ∀ (f:Fin 3->K[X]),(∑ j:Fin 3,f j)^2 = ∑ j:Fin 3,f j^2:=fun f=> by
     rw[Fin.sum_univ_three,Fin.sum_univ_three]
     calc
      (f 0+f 1+f 2)^2
       = f 0^2+f 1^2+f 2^2+2*(f 0*f 1+f 0*f 2+f 1*f 2):=by ring
      _=f 0^2+f 1^2+f 2^2:=by rw[h2p];ring
    rw[hfr];apply Finset.sum_congr rfl;intro j _
    rw[mul_pow,uAPp,<- pow_mul,mul_comm j.val 2]
   rw[hS2,Finset.mul_sum];apply Finset.sum_congr rfl;intro j _
   rw[eval_mul,eval_C,eval_pow,eval_X,hgj_eq j];ring
  rw[hf1_eq];ring
 have hRS_ne:(R*S)^2≠0:=by rw[<- hRS_sq];exact mul_ne_zero hR_ne D.u0K
 have hRS_deg:((R*S)^2).natDegree<=2*D.W_F-6*wY+2:=by
  rw[<- hRS_sq,natDegree_mul hR_ne D.u0K]
  have h1:=hR_deg;have h2:=D.uAGb;have h5:=D.hWF_lo
  omega
 have hdvd: ∀ i∈D.Az,(X-C (BinaryIRSProfile.domain i))^(2*D.k i)∣(R*S)^2:=by
  intro i hi
  set x:=BinaryIRSProfile.domain i
  have hd1:(X-C x)^(2*D.k i-1)∣(R*S)^2:=by
   rw[<-hRS_sq]
   exact dvd_mul_of_dvd_right (D.uABc i hi) R
  have o:=(le_rootMultiplicity_iff hRS_ne).mpr hd1
  have nr:R*S≠0:=fun h=> hRS_ne (by simp[h])
  have even:((R*S)^2).rootMultiplicity x=2*(R*S).rootMultiplicity x:=by
   rw[sq,rootMultiplicity_mul (mul_ne_zero nr nr)]
   omega
  exact (le_rootMultiplicity_iff hRS_ne).mp (by omega)
 have h:=utE D.Az BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  ((R*S)^2) hRS_ne _ hdvd
 exact (Nat.not_le_of_gt load) (h.trans hRS_deg)
theorem det_excess (D:ubN)
  (load:3*D.W_F-8*wY+1<2*(∑ i:I,detOrd (D.k i))):D.detM=0:=by
 by_contra ne
 have total:=utE Finset.univ (fun i:I=> BinaryIRSProfile.domain i^2)
  uAtb D.detM ne _ (fun i _=> D.uC8g i)
 have deg:=D.uDzD
 omega
end
end ProximityPrize.SubmissionBinaryLower.uzq
section
namespace ProximityPrize.SubmissionBinaryLower.uzq
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ucq ubw ucZ ucK
open ubY ubY.ubN ucV
open ubx (A linePow ufs)
open ukA (uep)
open ukB (u06)
open udD (u8Y uxs
 uqg uvk)
open scoped Classical BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 1800
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "R" => Polynomial K
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] ujV.uAHl
end ProximityPrize.SubmissionBinaryLower.uzq
end
section
namespace ProximityPrize.SubmissionBinaryLower.uzp
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubi ubw ucn ubY ubY.ubN
open ucD
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.uzp
end
section
namespace ProximityPrize.SubmissionBinaryLower.uzp
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubi ubw ucn ubY ubY.ubN
open ucD
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
open ucV ucK
open ukA (uep)
theorem uBFn {L:Type*} [Field L]
  (P:BiPoly (Polynomial L)) (x:L) (y:L[X]) (z:L):
  uep (lineShift P x y) z=shiftBi x (y.eval z) (uep P z):=by
 let e:=evalRingHom z
 let f:=Polynomial.mapRingHom e
 have hx:f.comp (compRingHom ((X:Polynomial (Polynomial L))+C (C x)))=
   (compRingHom (C x+X)).comp f:=by
  apply RingHom.ext
  intro Q
  change (Q.comp ((X:Polynomial (Polynomial L))+C (C x))).map e=
   (Q.map e).comp (C x+X)
  simp[Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,e,add_comm]
 change ((P.comp (X+C (C y))).map (compRingHom (X+C (C x)))).map f=
  ((P.map f).map (compRingHom (C x+X))).comp (C (C (y.eval z))+X)
 rw[Polynomial.map_map,hx,<-Polynomial.map_map]
 simp only[Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,
  Polynomial.coe_mapRingHom,e,Polynomial.coe_evalRingHom,eval_C]
 rw[add_comm (X:BiPoly L)]
 simp[f,e,coe_compRingHom,C_comp]
open ucZ
open ubx (linePow udz)
end ProximityPrize.SubmissionBinaryLower.uzp
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwP
open Polynomial ubi utQ uwO
open urL uzp BCHKSSubstitutionVanish
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
end ProximityPrize.SubmissionBinaryLower.uwP
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwP
open Polynomial ubi BCHKSSubstitutionVanish uzp
open uAQS (uA8M)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.uwP
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwP
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucZ ucK
open ubY uzp
open ubx (A ufs linePow udz)
open urL (InBox)
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.uwP
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwP
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucZ ucK ucz
open ubY ucq umH
open ubx (A ufs linePow udz)
open ukA (uep)
open ukB (usp u06)
open udD (PjZ CjZ BjZ u8Y uxs
 uqg uvk)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "Fld" => BinaryIRSProfile.Field
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
lemma map_PjZ {W_F:ℕ} (f_coord:KerDIdx wY W_F 1->Polynomial Fld) (j:Fin 3) (z:Fld)
  (D:ubN) (hWF:D.W_F=W_F)
  (hfc: ∀ e:KerDIdx wY W_F 1,(f_coord e).eval z=D.f_coord ⟨e.1,hWF ▸ e.2⟩):
  (PjZ f_coord j).map (Polynomial.evalRingHom z)=D.Pj j:=by
 subst hWF
 unfold PjZ ubN.Pj
 rw[Polynomial.map_sum]
 apply Finset.sum_congr rfl;intro e _
 split_ifs
 ·rw[Polynomial.map_monomial,Polynomial.coe_evalRingHom,hfc e]
 ·rw[Polynomial.map_zero]
lemma map_CjZ {W_F:ℕ} (f_coord:KerDIdx wY W_F 1->Polynomial Fld) (j:Fin 3) (z:Fld)
  (D:ubN) (hWF:D.W_F=W_F)
  (hfc: ∀ e:KerDIdx wY W_F 1,(f_coord e).eval z=D.f_coord ⟨e.1,hWF ▸ e.2⟩):
  (CjZ f_coord j).map (Polynomial.evalRingHom z)=D.Cj j:=by
 subst hWF
 unfold CjZ ubN.Cj
 rw[Polynomial.map_sum]
 apply Finset.sum_congr rfl;intro e _
 split_ifs
 ·rw[Polynomial.map_monomial,Polynomial.coe_evalRingHom,hfc e]
 ·rw[Polynomial.map_zero]
lemma map_BjZ {W_F:ℕ} (f_coord:KerDIdx wY W_F 1->Polynomial Fld) (j:Fin 3) (z:Fld)
  (D:ubN) (hWF:D.W_F=W_F)
  (hfc: ∀ e:KerDIdx wY W_F 1,(f_coord e).eval z=D.f_coord ⟨e.1,hWF ▸ e.2⟩):
  (BjZ f_coord j).map (Polynomial.evalRingHom z)=D.Bj j:=by
 subst hWF
 unfold BjZ ubN.Bj
 rw[Polynomial.map_sum]
 apply Finset.sum_congr rfl;intro e _
 split_ifs
 ·rw[Polynomial.map_monomial,Polynomial.coe_evalRingHom,hfc e]
 ·rw[Polynomial.map_zero]
noncomputable def pivot {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (a b j:ℕ):K[X]:=
 (twCoeff (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc) a b).coeff j
theorem uAWC {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):
  ∃ a b j:I->ℕ,∀ i,a i+b i=f.k i/\pivot f i (a i) (b i) (j i)≠0:=by
 have each (i:I): ∃ a b j,a+b=f.k i/\pivot f i a b j≠0:=by
  obtain ⟨a,b,sum,ne⟩:=f.exactOrd i
  by_contra! no
  apply ne
  apply Polynomial.ext
  intro j
  exact (no a b j sum).trans (coeff_zero _).symm
 choose a b j h using each
 exact ⟨a,b,j,h⟩
theorem uAWB {u₀ u₁:I-> K} {q H:ℕ} (f:Model u₀ u₁ q) (hf:mixed q f.F<= H)
  (i:I) (a b j:ℕ):(pivot f i a b j).natDegree<= H:=by
 unfold pivot twCoeff
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro n hn
 by_contra nz
 have cap:=uAeL (by decide:0< wY) (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
  (ubx.ugF u₀ u₁ q i) f.fc f.F f.eq hf f.degree a
 have goal:=cap.seed j b n nz
 simp only[zero_mul,zero_add,one_mul] at goal
 omega
end ProximityPrize.SubmissionBinaryLower.uwP
end
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ubl (wY N)
open ubi ubw ucq ubY
open ucZ ucK ucz umH ucV
open ubx (A linePow ufs)
open ukA (uep)
open ukB (usp u06)
open udD (G_val u8Y uxs
 uqg uvk)
open ueK (exceptional leading leading_ne usK ura uqz)
open uwP (pivot uAWC uAWB)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
structure NativeAt {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q)
  (z:K) (P:K[X]) (Az:Finset I) where
 D:ubN
 weight:D.W_F=f.WF
 orders:D.k=f.k
 received: ∀ i,D.y i=u₀ i+z^q*u₁ i
 contact:D.F=ubu f.F z
 coord: ∀ e:KerDIdx wY f.WF 1,
  (f.fc e).eval z=D.f_coord ⟨e.val,by rw[weight];exact e.property⟩
 message:D.P=P
 fitSet:D.Az=Az
 exactOrder: ∀ i,¬twOrdGE
  (∑ e,locC (D.f_coord e)*udF (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1)
 slopeFibre: ∀ i,D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0↔exceptional f i
 primitiveFibre: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0
 oddStable: ∀ i j,j=3\/j=5 ->
  ((D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff j=0 ↔
   (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff j=0)
 shift4Stable72: ∀ i,((taylor (D.y i) (D.f0.map (evalRingHom (BinaryIRSProfile.domain i)))).coeff 4=0 ↔
   (taylor (linePow u₀ u₁ q i) (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i))).coeff 4=0)
 oddStable4: ∀ i,((D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0 ↔
   (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 4=0)
 forcedFits: ∀ i,D.k i=3->i∈D.Az
 fullFits: ∀ i,i∈D.Az↔D.P.eval (BinaryIRSProfile.domain i)=D.y i
 slopeDegree71: ∀ i,¬exceptional f i ->
   (D.f1.map (evalRingHom (BinaryIRSProfile.domain i))).natDegree =
     (evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)).natDegree
private theorem fibre_swap {F:Type*} [Field F] (g:BiPoly (Polynomial F)) (x z:F):
  (evalXAt g x).map (evalRingHom z)=(uep g z).map (evalRingHom x):=by
 apply Polynomial.ext_iff.mpr
 intro j
 simpa only [evalXAt,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
  Polynomial.coe_evalRingHom,eval_C] using
  (Polynomial.eval_map_apply (p:=g.coeff j) (evalRingHom z) (C x)).symm
private theorem uBFl {u₀ u₁:I-> K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<= H) (x:K) (j:ℕ):
  ((evalXAt (f.F.coeff 0) x).coeff j).natDegree<= H-q*j:=by
 let g:=evalXAt (f.F.coeff 0) x
 let b:=(f.F.coeff 0).coeff j
 change (g.coeff j).natDegree<= H-q*j
 rw[show g.coeff j=Polynomial.eval (C x) b by
  unfold g at ⊢
  simp only[evalXAt,coeff_map,Polynomial.coe_evalRingHom]
  rfl]
 rw[b.eval_eq_sum_range' (Nat.lt_succ_self b.natDegree)]
 apply natDegree_sum_le_of_forall_le
 intro k _
 apply natDegree_mul_le.trans
 have hp:((C x:K[X])^k).natDegree=0:=by rw[<-map_pow,natDegree_C]
 rw[hp,add_zero]
 by_cases n:b.coeff k=0
 ·simp[n]
 exact Nat.le_sub_of_add_le (by simpa using (ujW q H f.F).mp height 0 j k n)
private theorem uCX7 {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q)
  (ht:mixed q f.F<=42*q) (i:I):
  ((taylor (linePow u₀ u₁ q i) (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i))).coeff 4).natDegree<=38*q:=by
 let a:=evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)
 let l:=linePow u₀ u₁ q i
 have hd:a.natDegree<6:=Nat.lt_succ_of_le (natDegree_map_le.trans (f.degree 0))
 have ha (j:ℕ):(a.coeff j).natDegree<=42*q-q*j:=uBFl f ht _ j
 have hl:l.natDegree<=q:=ubx.ugF _ _ _ _
 have h:(taylor l a).coeff 4=∑ j∈Finset.range 6,a.coeff j*(l^(j-4)*(j.choose 4:K[X])):=by
  nth_rw 1 [a.as_sum_range' 6 hd]
  simp only[map_sum,Polynomial.finsetSum_coeff,taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]
 change ((taylor l a).coeff 4).natDegree<=38*q
 rw[h]
 apply natDegree_sum_le_of_forall_le
 intro j hj
 by_cases small:j<4
 ·simp[Nat.choose_eq_zero_of_lt small]
 have low:4<=j:=by omega
 have high:j<=5:=by have k:=Finset.mem_range.mp hj;omega
 refine natDegree_mul_le.trans (Nat.add_le_add (ha j) natDegree_mul_le |>.trans ?_)
 rw[natDegree_pow,natDegree_natCast,add_zero]
 interval_cases j <;> norm_num <;> omega
private theorem uDbC {u₀ u₁:I-> K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<= H) (x:K):
  (evalXAt (f.F.coeff 1) x).leadingCoeff.natDegree<= H:=by
 let g:=evalXAt (f.F.coeff 1) x
 let b:=(f.F.coeff 1).coeff g.natDegree
 change g.leadingCoeff.natDegree<= H
 rw[<-coeff_natDegree,show g.coeff g.natDegree=Polynomial.eval (C x) b by
  unfold g at ⊢
  simp only[evalXAt,coeff_map,Polynomial.coe_evalRingHom]
  rfl]
 rw[b.eval_eq_sum_range' (Nat.lt_succ_self b.natDegree)]
 apply natDegree_sum_le_of_forall_le
 intro j _
 apply natDegree_mul_le.trans
 have hp:((C x:K[X])^j).natDegree=0:=by rw[<-map_pow,natDegree_C]
 rw[hp,add_zero]
 by_cases n:b.coeff j=0
 ·simp[n]
 exact ((ujW q H f.F).mp height 1 g.natDegree j n).trans' (Nat.le_add_right _ _)
private theorem uBAA {p:K[X][X]} {z:K}
  (live:p.leadingCoeff.eval z≠0):p.map (evalRingHom z)≠0:=by
 intro hz
 have h:=congrArg (fun a:K[X]=> a.coeff p.natDegree) hz
 rw[coeff_map,coeff_zero,Polynomial.coe_evalRingHom,coeff_natDegree] at h
 exact live h
private theorem uBFA (p:I-> K[X]) (q:ℕ)
  (h: ∀ i,(p i).natDegree<=42*q):
  (Finset.univ.biUnion fun i=> (p i).roots.toFinset).card<=2097152*(42*q):=by
 classical
 calc
  _ <= ∑ i:I,(p i).roots.toFinset.card:=Finset.card_biUnion_le
  _ <= ∑ _i:I,42*q:=by
   apply Finset.sum_le_sum
   intro i _
   exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (h i))
  _=_:=by simp[BinaryIRSProfile.card_index,nsmul_eq_mul]
private theorem uBE9 (p:I-> K[X]) (q:ℕ)
  (h: ∀ i,(p i).natDegree<=q):
  (Finset.univ.biUnion fun i=> (p i).roots.toFinset).card<=2097152*(q):=by
 classical
 calc
  _ <= ∑ i:I,(p i).roots.toFinset.card:=Finset.card_biUnion_le
  _ <= ∑ _i:I,q:=by
   apply Finset.sum_le_sum
   intro i _
   exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (h i))
  _=_:=by simp[BinaryIRSProfile.card_index,nsmul_eq_mul]
private theorem uCBT {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q)
  (lo:5242874<= f.WF) (hi:f.WF<=5872020)
  (z:K) (P:K[X]) (Az:Finset I)
  (pd:P.natDegree<= wY) (pa:A<= Az.card)
  (fit: ∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (van:evalContact (ubu f.F z) P=0)
  (quart:(uep (f.F.coeff 1) z).natDegree=4)
  (res:resultant (uep (f.F.coeff 0) z) (uep (f.F.coeff 1) z) 5 4≠0)
  (i:I) (j₁ j₂ j₃:ℕ) (tot:j₁+j₂=f.k i) (pivotLive:(pivot f i j₁ j₂ j₃).eval z≠0):
  let D:=(ujV.uAHl f lo hi z P Az pd pa fit van quart res).val
  ¬twOrdGE (∑ e,locC (D.f_coord e)*udF
   (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1):=by
 let D:=(ujV.uAHl f lo hi z P Az pd pa fit van quart res).val
 have kd:D.k i=f.k i:=rfl
 have evalLocal:
   evalZLocal (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc) z=
    ∑ e,locC (D.f_coord e)*udF (BinaryIRSProfile.domain i) (D.y i) e.val:=by
  unfold localized
  rw[show (∑ e,locC (D.f_coord e)*udF (BinaryIRSProfile.domain i) (D.y i) e.val)=
    ∑ e:KerDIdx wY f.WF 1,locC ((f.fc e).eval z)*
     udF (BinaryIRSProfile.domain i) (u₀ i+z^q*u₁ i) e.val from rfl]
  unfold evalZLocal
  rw[Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro e _
  change evalZLocal (locC (f.fc e)*udF (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ q i) e.val) z=_
  rw[usr,uwo,
   uya,ubx.udz]
 have ep:=congrArg (fun Q:LocalPoly K=> (twCoeff Q j₁ j₂).coeff j₃) evalLocal
 have px:
   (pivot f i j₁ j₂ j₃).eval z=
    (twCoeff (∑ e,locC (D.f_coord e)*udF (BinaryIRSProfile.domain i) (D.y i) e.val)
     j₁ j₂).coeff j₃:=by
  simpa only [evalZLocal,twCoeff,pivot,coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom] using ep
 change ¬twOrdGE _ (D.k i+1)
 intro o
 apply pivotLive
 rw[px,o j₁ j₂ (by rw[kd,<-tot];omega),coeff_zero]
private theorem uAGC {F J:Type*} [Field F] [Fintype J] [DecidableEq F]
  (p:J-> F[X]) (z:F) (out:z∉Finset.univ.biUnion (fun i=> (p i).roots.toFinset))
  (i:J) (pn:p i≠0):(p i).eval z≠0:=by
 classical
 intro e
 exact out (Finset.mem_biUnion.mpr
  ⟨i,Finset.mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots pn).mpr e)⟩)
private theorem avoid_four {F:Type*} [DecidableEq F] (z:F) (A B C D:Finset F)
  (h:z∉(A∪B)∪(C∪D)):z∉A/\z∉B/\z∉C/\z∉D:=by
 simpa [not_or] using h
theorem uBEw {u₀ u₁:I-> K} {q:ℕ} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (lo:5242874<= f.WF) (hi:f.WF<=5872020) (seed:wYZ q f.F<=1902) (ht:mixed q f.F<=42*q)
  (S:Finset K) (P:K-> K[X]) (Az:K-> Finset I)
  (pd: ∀ z∈S,(P z).natDegree<= wY)
  (van: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (pa: ∀ z∈S,A<=(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i):
  ∃ E:Finset K,E.card<=500000000*q/\∀ z∈S\E,Nonempty (NativeAt f z (P z) (Az z)):=by
 classical
 obtain ⟨a,b,j,piv⟩:=uAWC f
 let α (i:I):=pivot f i (a i) (b i) (j i)
 let β (i:I):=if exceptional f i then leading f i
  else (evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)).leadingCoeff
 have βne (i:I):β i≠0:=by
  unfold β
  split_ifs with h
  ·exact leading_ne f i h
  ·exact leadingCoeff_ne_zero.mpr h
 have βcap (i:I):(β i).natDegree<=42*q:=by
  unfold β
  split_ifs
  ·exact usK f ht i
  ·exact uDbC f ht _
 let B₀:=Finset.univ.biUnion fun i=> (α i).roots.toFinset
 let B₁:=Finset.univ.biUnion fun i=> (β i).roots.toFinset
 have c₀:B₀.card<=2097152*(42*q):=uBFA α q (fun i=> uAWB f ht i _ _ _)
 have c₁:B₁.card<=2097152*(42*q):=uBFA β q βcap
 let f₀:=f.F.coeff 0
 let f₁:=f.F.coeff 1
 have ne:f₁≠0:=by
  change f.F.coeff 1≠0
  rw[<-f.slope,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr f.irreducible.ne_zero
 obtain ⟨_,_,rel⟩:=u06 f.F f.lifted f.slope (by rw[f.quartic];decide)
 rw[f.quartic] at rel
 let R:=resultant f₀ f₁ 5 4
 have Rn:R≠0:=u8Y (f.degree 0) f.quartic ne rel
 have h0: ∀ j a,((f₀.coeff j).coeff a).natDegree<=1902:=fun j a=> unG seed 0 j a
 have h1: ∀ j a,((f₁.coeff j).coeff a).natDegree<=1902:=fun j a=> unG seed 1 j a
 let B₂:=S.filter fun z=> (uep f₁ z).natDegree≠4
 let B₃:=S.filter fun z=> R.map (evalRingHom z)=0
 have c₂:B₂.card<=1902:=by
  simpa only [B₂,show f₁.natDegree=4 from f.quartic] using uxs f₁ ne h1 S
 have c₃:B₃.card<=9*1902:=uqg R Rn
  (uvk f₀ f₁ 5 4 1902 h0 h1) S
 let test (j:ℕ) (i:I):=(evalXAt f₀ (BinaryIRSProfile.domain i)).coeff j
 let forbid (j:ℕ):=Finset.univ.biUnion fun i=> (test j i).roots.toFinset
 have size (j:ℕ):(forbid j).card<=2097152*(42*q-q*j):=
  uBE9 (test j) _ (fun i=> uBFl f ht _ _)
 let moved (i:I):=(taylor (linePow u₀ u₁ q i) (evalXAt f₀ (BinaryIRSProfile.domain i))).coeff 4
 let movedBad:=Finset.univ.biUnion fun i=> (moved i).roots.toFinset
 have cm:movedBad.card<=2097152*(38*q):=uBE9 moved _ (uCX7 f ht)
 let main:=(B₀∪B₁)∪(B₂∪B₃)
 let E:=main∪((forbid 3∪forbid 5)∪(forbid 4∪movedBad))
 refine ⟨E,?_,?_⟩
 ·have e:=(Finset.card_union_le (B₀∪B₁) (B₂∪B₃)).trans
   (Nat.add_le_add (Finset.card_union_le B₀ B₁) (Finset.card_union_le B₂ B₃))
  change main.card<=_ at e
  have e':E.card<=main.card+((2097152*(42*q-q*3)+2097152*(42*q-q*5))+
    (2097152*(42*q-q*4)+2097152*(38*q))):=by
   exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
     ((Finset.card_union_le _ _).trans (Nat.add_le_add (size 3) (size 5)))
     ((Finset.card_union_le _ _).trans (Nat.add_le_add (size 4) cm)))) _)
  omega
 intro z hz
 have mem:=(Finset.mem_sdiff.mp hz).1
 have outside:z ∉ main∪((forbid 3∪forbid 5)∪(forbid 4∪movedBad)):=(Finset.mem_sdiff.mp hz).2
 simp only[Finset.mem_union,not_or] at outside
 have out:=outside.1
 have no (j:ℕ) (hj:j=3\/j=5):z ∉ forbid j:=by
  rcases hj with rfl|rfl
  ·exact outside.2.1.1
  ·exact outside.2.1.2
 obtain ⟨out₀,out₁,out₂,out₃⟩:=avoid_four z B₀ B₁ B₂ B₃ out
 have live₀ (i:I):(α i).eval z≠0:=uAGC α z out₀ i (piv i).2
 have live₁ (i:I):(β i).eval z≠0:=uAGC β z out₁ i (βne i)
 have quart:(uep f₁ z).natDegree=4:=by
  by_contra h
  exact out₂ (Finset.mem_filter.mpr ⟨mem,h⟩)
 have hzR:R.map (evalRingHom z)≠0:=fun e=> out₃ (Finset.mem_filter.mpr ⟨mem,e⟩)
 have r:resultant (uep f₀ z) (uep f₁ z) 5 4≠0:=by
  have e:=resultant_map_map f₀ f₁ 5 4 (Polynomial.mapRingHom (evalRingHom z))
  change (resultant f₀ f₁ 5 4).map (evalRingHom z)≠0 at hzR
  rw[<-Polynomial.coe_mapRingHom,<-e] at hzR
  simpa only [uep] using hzR
 let fit: ∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=
  fun i hi=> (agree z mem i).mp hi
 let d:=ujV.uAHl f lo hi z (P z) (Az z)
  (pd z mem) (pa z mem) fit (van z mem) quart r
 let D:=d.val
 have eqF:D.F=ubu f.F z:=by
  rw[f.eq,usp,ubN.F]
  rfl
 have eq₀:D.f0=uep f₀ z:=by
  rw[ubN.f0,eqF]
  simp only[ubu,uep,coeff_map,Polynomial.coe_mapRingHom]
  rfl
 have eq₁:D.f1=uep f₁ z:=d.property.2.2.1
 have slope (i:I):D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0↔exceptional f i:=by
  rw[eq₁,<-fibre_swap]
  constructor
  ·intro z0
   by_contra h
   have l:=live₁ i
   simp only[β,ite_eq_right h] at l
   exact (uBAA l) z0
  ·intro h
   change evalXAt f₁ (BinaryIRSProfile.domain i)=0 at h
   rw[h,Polynomial.map_zero]
 refine ⟨{
  D:=D,weight:=d.property.1,orders:=d.property.2.1,
  received:=fun _=> rfl,contact:=eqF,coord:=fun _=> rfl,message:=d.property.2.2.2.1,fitSet:=d.property.2.2.2.2,
  exactOrder:=fun i=> uCBT f lo hi z (P z) (Az z)
   (pd z mem) (pa z mem) fit (van z mem) quart r i (a i) (b i) (j i) (piv i).1 (live₀ i),
  slopeFibre:=slope,
  slopeDegree71:=by
    intro i reg
    rw[eq₁,<-fibre_swap]
    apply natDegree_map_of_leadingCoeff_ne_zero
    simpa only [β,ite_eq_right reg,Polynomial.coe_evalRingHom] using live₁ i,
  oddStable:=?_,shift4Stable72:=?_,oddStable4:=?_,
  primitiveFibre:=?_,forcedFits:=?_,fullFits:=fun i=> agree z mem i }⟩
 ·intro i
  by_cases ex:exceptional f i
  ·left
   rw[eq₀,<-fibre_swap]
   exact uBAA (by simpa only [β,ite_eq_left ex,leading,f₀] using live₁ i)
  ·exact Or.inr (fun e=> ex ((slope i).mp e))
 ·intro i j hj
  rw[eq₀,<-fibre_swap,coeff_map,Polynomial.coe_evalRingHom]
  change (test j i).eval z=0↔test j i=0
  exact ⟨fun h=> by
   by_contra hn
   exact uAGC (test j) z (no j hj) i hn h,fun h=> by rw[h,eval_zero]⟩
 ·intro i
  rw[eq₀,<-fibre_swap]
  have ey:D.y i=evalRingHom z (linePow u₀ u₁ q i):=by
   rw[Polynomial.coe_evalRingHom,ubx.udz]
   rfl
  rw[ey,<-Polynomial.map_taylor,coeff_map,Polynomial.coe_evalRingHom]
  change (moved i).eval z=0↔moved i=0
  exact ⟨fun h=> by
   by_contra hn
   exact uAGC moved z outside.2.2.2 i hn h,fun h=> by rw[h,eval_zero]⟩
 ·intro i
  rw[eq₀,<-fibre_swap,coeff_map,Polynomial.coe_evalRingHom]
  change (test 4 i).eval z=0↔test 4 i=0
  exact ⟨fun h=> by
   by_contra hn
   exact uAGC (test 4) z outside.2.2.1 i hn h,fun h=> by rw[h,eval_zero]⟩
 ·intro i th
  have t:f.k i=3:=by rw[<-d.property.2.1];exact th
  have be:=uqz f i t
  have lead:(leading f i).eval z≠0:=by simpa only [β,ite_eq_left be] using live₁ i
  exact (agree z mem i).mpr (ura f i t z lead (P z) (van z mem))
end
section
open ubl (wY)
open ubi BCHKSSubstitutionVanish ucV
open udo ucT.Weighted
open ubx (A ufs linePow uhQ)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
inductive SliceTicket (u₀ u₁:I-> K) (q:ℕ) (S:Finset K)
  (P:K-> K[X]) (Az:K-> Finset I) (budget:ℕ):Prop
 | ordinary (Q:BiPoly (Polynomial K)) (degree height:ℕ)
   (nonzero:Q≠0) (deg:Q.natDegree<= degree)
   (seed: ∀ j x,((Q.coeff j).coeff x).natDegree<= height)
   (capture: ∀ z∈S,triEval Q z (P z)=0)
   (paid:max (height:ℚ) (uhQ q degree height)<= budget)
 | lineOrder (Q:BiPoly (Polynomial K)) (m degree height weight gap:ℕ)
   (witness:CapWitness)
   (check:uhe.allowance m degree weight gap q height budget witness=true)
   (nonzero:Q≠0) (deg:Q.natDegree<= degree)
   (seed: ∀ j x,((Q.coeff j).coeff x).natDegree<= height)
   (spatial:ubm Q wY<= weight)
   (capture: ∀ z∈S,triEval Q z (P z)=0)
   (deficit: ∀ z∈S,(ubm Q wY:ℤ)-
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
    (2*(m:ℤ))*((Az z).card-(A:ℤ))<=(gap:ℤ))
theorem SliceTicket.card_le {u₀ u₁:I-> K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {budget:ℕ}
  (t:SliceTicket u₀ u₁ q S P Az budget)
  (deg: ∀ z∈S,(P z).natDegree<= wY)
  (many: ∀ z∈S,A<=(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):S.card<= budget:=by
 cases t with
 | ordinary Q d T qn qd hs van paid=>
  have qp:1<= q:=by omega
  have h:=ubx.un4 u₀ u₁ q qp Q d T qn qd hs S P Az
   deg van many (fun z hz i hi=> (agree z hz i).mp hi) bad
  exact (Nat.cast_le (α:=ℚ)).mp (h.trans paid)
 | lineOrder Q m d T W g wit chk qn qd hs qw van dg=>
  exact (Nat.cast_le (α:=ℚ)).mp
   (uAQR.uBCG u₀ u₁ m d T W g q budget wit hq chk Q qn qw qd hs
    S P Az deg van many agree bad dg)
def FamilyPayment (u₀ u₁:I-> K) (q:ℕ) (S:Finset K)
  (P:K-> K[X]) (Az:K-> Finset I) (budget:ℕ):Prop:=
 ∃ (E:Finset K) (n:ℕ) (parts:Fin n-> Finset K) (cost:Fin n->ℕ),
  (∀ i,parts i⊆S)/\S⊆E∪Finset.univ.biUnion parts /\
   (∀ i,SliceTicket u₀ u₁ q (parts i) P Az (cost i))/\E.card+(∑ i,cost i)<= budget
theorem uBXY {u₀ u₁:I-> K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {budget:ℕ}
  (pay:FamilyPayment u₀ u₁ q S P Az budget)
  (deg: ∀ z∈S,(P z).natDegree<= wY)
  (many: ∀ z∈S,A<=(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  S.card<= budget:=by
 classical
 obtain ⟨E,n,parts,cost,sub,cover,tickets,total⟩:=pay
 have prices: ∀ i,(parts i).card<= cost i:=fun i=>
  (tickets i).card_le hq (fun z hz=> deg z (sub i hz)) (fun z hz=> many z (sub i hz))
   (fun z hz=> agree z (sub i hz)) (fun z hz=> bad z (sub i hz))
 calc
  _<=(E∪Finset.univ.biUnion parts).card:=Finset.card_le_card cover
  _<= E.card+(Finset.univ.biUnion parts).card:=Finset.card_union_le _ _
  _<= E.card+(∑ i,(parts i).card):=Nat.add_le_add_left Finset.card_biUnion_le _
  _<= E.card+(∑ i,cost i):=Nat.add_le_add_left (Finset.sum_le_sum (fun i _=> prices i)) _
  _<=_:=total
end
end ProximityPrize.SubmissionBinaryLower.ucb
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucZ ucK
open ubY ubY.ubN
open ubx (A ufs linePow)
open udD (G_val)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
structure ResidualWindow {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Prop where
 lower:5242874<= f.WF
 upper:f.WF<5872020
 weightCap:f.WF<=5667430
 seed:wYZ q f.F<=1902
 height:mixed q f.F<=42*q
 charge:uc1.charge f<282504
theorem gap_native (D:ubN):
  G_val D.W_F D.k D.Az=(D.W_F:ℤ)-1048574-(D.a1+3*D.a2+5*D.a3:ℕ)+(D.a0:ℤ):=by
 unfold G_val
 simp only[ubN.a0,ubN.a1,ubN.a2,ubN.a3]
 rfl
private theorem uD1N (D:ubN) (few:D.Az.card<=1483004)
  (gap:G_val D.W_F D.k D.Az<81301):
  D.W_F<=5578886+2*D.n3:=by
 have a:=D.u9z
 have b:=D.a_le_n.2.2.2
 rw[gap_native] at gap
 push_cast at gap
 omega
private theorem uCbg (D:ubN):0<= G_val D.W_F D.k D.Az:=by
 have a:=D.uAZT
 have lo:=D.hWF_lo
 have ww:wY<= D.W_F:=by norm_num[wY] at lo ⊢;omega
 have a':=Int.ofNat_le.mpr a
 push_cast [Nat.cast_sub ww] at a'
 rw[gap_native]
 norm_num[wY] at a'
 push_cast
 omega
structure LowRepresentative {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):Prop where
 shell:d.D.Az.card<=1483004
 gapLo:0<= G_val d.D.W_F d.D.k d.D.Az
 gapHi:G_val d.D.W_F d.D.k d.D.Az<=81300
 density:2*(d.D.W_F:ℤ)-6*wY+2< u3U.density d.D.k d.D.Az
 orderCap: ∀ i,d.D.k i<=3
 weightHi:d.D.W_F<=5578886+2*d.D.n3
 n3Cap:d.D.n3<=94168
 degreeHi:d.D.W_F<=5667430
theorem uA8h {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (window:ResidualWindow f) (d:NativeAt f z P Az)
  (low:Az.card<1483005) (gap:G_val f.WF f.k Az<81301)
  (dense:2*(f.WF:ℤ)-6*wY+2< u3U.density f.k Az):
  LowRepresentative d:=by
 have low':d.D.Az.card<=1483004:=by rw[d.fitSet];omega
 have gp:G_val d.D.W_F d.D.k d.D.Az<81301:=by rw[d.weight,d.orders,d.fitSet];exact gap
 have dense':2*(d.D.W_F:ℤ)-6*wY+2< u3U.density d.D.k d.D.Az:=by
  rw[d.weight,d.orders,d.fitSet]
  exact dense
 have kcap (i:I):d.D.k i<=3:=by
  rw[d.orders]
  exact BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have n3:d.D.n3=(uc1.forced f).card:=by
  unfold ubN.n3 uc1.forced
  apply congrArg Finset.card
  ext i
  simp only[Finset.mem_filter,Finset.mem_univ,true_and,<-d.orders]
  have cap:=kcap i
  omega
 have n3cap:d.D.n3<=94168:=by
  have a:=window.charge
  unfold uc1.charge at a
  omega
 have hi:=uD1N d.D low' gp
 have degHi:d.D.W_F<=5667430:=d.weight.symm ▸ window.weightCap
 exact ⟨low',uCbg d.D,by omega,dense',kcap,hi,n3cap,degHi⟩
theorem uA9o (D:ubN)
  (detLoad:3*D.W_F-8*wY+1<2*(∑ i:I,detOrd (D.k i)))
  (fitLoad:2*D.W_F-6*wY+2<∑ i∈D.Az,2*D.k i):
  EscapeUZero D\/Nonempty (ubh D):=by
 obtain ⟨p,c,b,ne,cop,rel⟩:=D.uCBc (uzq.det_excess D detLoad)
 have pn:p≠0:=by
  intro hz
  subst p
  exact uzq.uAng D fitLoad
   (ne.resolve_left (not_not.mpr rfl)) (fun d=> cop d (dvd_zero _))
   (fun j=> by simpa using rel j)
 by_cases h:p.comp (X^2)*D.P+b.comp (X^2)+X*c.comp (X^2)=0
 ·exact Or.inl ⟨p,c,b,pn,cop,rel,h⟩
 ·exact Or.inr ⟨⟨p,c,b,pn,cop,rel,h⟩⟩
end ProximityPrize.SubmissionBinaryLower.ucb
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ucZ
open utQ uwO
open BCHKSSubstitutionVanish ucV
open ubx (linePow udz uhQ)
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
set_option maxRecDepth 5100
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.ucb
end
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open udD (G_val)
open ucZ ubY
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
structure GeometricRepresentative {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):Prop where
 gapLo:0<= G_val d.D.W_F d.D.k d.D.Az
 degreeHi:d.D.W_F<=5667430
 orderCap: ∀ i,d.D.k i<=3
end ProximityPrize.SubmissionBinaryLower.ucb
namespace ProximityPrize.SubmissionBinaryLower.uD2R
open Polynomial ubl ubY
set_option maxHeartbeats 600000
end ProximityPrize.SubmissionBinaryLower.uD2R
end
end
