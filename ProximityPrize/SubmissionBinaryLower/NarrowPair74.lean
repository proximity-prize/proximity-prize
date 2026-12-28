import ProximityPrize.SubmissionBinaryLower.NarrowPrefix67
import ProximityPrize.SubmissionBinaryLower.JPaint65
import ProximityPrize.SubmissionBinaryLower.Root67
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ucG.uAoE
open Polynomial ucw uoI ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

private theorem uAVm {a:F[X]} (ha:0<a.natDegree):a≠0:=by
 intro z;rw[z,natDegree_zero] at ha;omega

private theorem lead74 {a b c h:F[X]} (an:a≠0)
 (db:b.natDegree≤16) (dc:c.natDegree≤16) (dh:h.natDegree=128):
 (a*h^2+b*h+c).natDegree=a.natDegree+256:=by
 have hn:h≠0:=uAVm (by omega)
 have d0:=natDegree_mul an (pow_ne_zero 2 hn)
 rw[natDegree_pow,dh] at d0
 have d1:(b*h).natDegree≤144:=natDegree_mul_le.trans (by omega)
 rw[add_assoc,natDegree_add_eq_left_of_natDegree_lt ((natDegree_add_le _ _).trans_lt (by omega))]
 omega

/-- A common denominator of two quadratic rows forces the resultant to vanish.
    Squaring the residual linear rows lets us cancel the leading minor directly. -/
private theorem uA85 {a b c A B D h w e p:F[X]}
 (cp:IsCoprime e p) (wn:w≠0)
 (lo:161≤e.natDegree) (hi:e.natDegree≤198) (cmp:p.natDegree≤e.natDegree)
 (da:a.natDegree≤16) (db:b.natDegree≤16) (dc:c.natDegree≤16)
 (dA:A.natDegree≤16) (dB:B.natDegree≤16) (dD:D.natDegree≤16)
 (dh:h.natDegree=128)
 (eq:a*h^2+b*h+c=w*e) (eq':A*h^2+B*h+D=w*p):False:=by
 have en:e≠0:=uAVm (by omega)
 have an:a≠0:=by
  intro z
  have t:=(natDegree_add_le (b*h) c).trans (max_le (natDegree_mul_le.trans
    (show b.natDegree+h.natDegree≤144 by omega)) (by omega))
  rw[z,zero_mul,zero_add] at eq
  rw[eq,natDegree_mul wn en] at t;omega
 have sz:=lead74 an db dc dh
 rw[eq,natDegree_mul wn en] at sz
 have lead:A.natDegree≤a.natDegree:=by
  by_cases z:A=0
  ·simp [z]
  have v:=lead74 z dB dD dh
  rw[eq'] at v
  have t:=natDegree_mul_le (p:=w) (q:=p)
  omega
 let M:=a*B-A*b
 let N:=a*D-A*c
 let Q:=b*D-B*c
 have dm:M.natDegree≤a.natDegree+16:=(natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 have dn:N.natDegree≤a.natDegree+16:=(natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 have dq:Q.natDegree≤32:=(natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 have r:M*h+N=w*(a*p-A*e):=by
  unfold M N;linear_combination a*eq'-A*eq
 have t:N*h+Q=w*((a*h+b)*p-(A*h+B)*e):=by
  unfold N Q;linear_combination (a*h+b)*eq'-(A*h+B)*eq
 have det:M*Q=N^2:=by
  by_contra ne
  have sub:w∣M*Q-N^2:=⟨M*((a*h+b)*p-(A*h+B)*e)-N*(a*p-A*e),by linear_combination M*t-N*r⟩
  have sz0:=natDegree_le_of_dvd sub (sub_ne_zero.mpr ne)
  have cap:(M*Q-N^2).natDegree≤a.natDegree+48:=(natDegree_sub_le _ _).trans
   (max_le (natDegree_mul_le.trans (by omega)) (by rw[natDegree_pow];omega))
  omega
 have mn:M≠0:=by
  intro z
  rw[z,zero_mul] at det
  rw[z,zero_mul,zero_add,eq_zero_of_pow_eq_zero det.symm] at r
  have u:=(mul_eq_zero.mp r.symm).resolve_left wn
  have dv:e∣a:=cp.dvd_of_dvd_mul_right ⟨A,by rw[sub_eq_zero.mp u,mul_comm]⟩
  have:=natDegree_le_of_dvd dv an
  omega
 let U:=M*(a*h+b)-N*a
 let V:=M*(A*h+B)-N*A
 have rel:p*U=e*V:=by
  apply mul_left_cancel₀ wn
  unfold U V
  linear_combination det-M*t+N*r
 have un:U≠0:=by
  intro z
  have hn:h≠0:=uAVm (by omega)
  have d:=natDegree_mul an hn
  have hd:=natDegree_add_eq_left_of_natDegree_lt (show b.natDegree<(a*h).natDegree by omega)
  have nz:a*h+b≠0:=uAVm (by omega)
  have d0:=natDegree_mul mn nz
  have dn0:=natDegree_mul_le (p:=N) (q:=a)
  rw[sub_eq_zero.mp z] at d0
  omega
 let X₀:=M*(a*h+b)^2+Q*a^2
 let X₁:=M*(A*h+B)^2+Q*A^2
 have two:(2:F[X])=0:=CharTwo.two_eq_zero
 have sq0:U^2=M*X₀:=by
  unfold U X₀
  rw[sub_sq,two,zero_mul,zero_mul,sub_zero,mul_pow N a,←det];ring
 have sq1:V^2=M*X₁:=by
  unfold V X₁
  rw[sub_sq,two,zero_mul,zero_mul,sub_zero,mul_pow N A,←det];ring
 have nz:X₀≠0:=by intro q;apply pow_ne_zero 2 un;rw[sq0,q,mul_zero]
 have cross:p^2*X₀=e^2*X₁:=by
  apply mul_left_cancel₀ mn
  rw[mul_left_comm,←sq0,mul_left_comm M,←sq1,←mul_pow,←mul_pow,rel]
 have pc:IsCoprime (e^2) (p^2):=IsCoprime.pow cp
 have div:e^2∣X₀:=pc.dvd_of_dvd_mul_left ⟨X₁,cross⟩
 have bound:=natDegree_le_of_dvd div nz
 rw[natDegree_pow] at bound
 have row:(a*h+b).natDegree≤144:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 have cap:X₀.natDegree≤320:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans (by rw[natDegree_pow];omega))
   (natDegree_mul_le.trans (by rw[natDegree_pow];omega)))
 omega

theorem uAeP (i : ℕ) (p q : F[X]) :
    residue 128 i (p * q ^ 128) = residue 128 i p * q ^ 128 := by
  ext n
  rw [coeff_residue, coeff_mul, coeff_mul]
  split_ifs with h
  · apply Finset.sum_congr rfl
    rintro ⟨u, v⟩ mem
    have eq : u + v = n := Finset.mem_antidiagonal.mp mem
    dsimp only
    by_cases z : (q ^ 128).coeff v = 0
    · rw [z, mul_zero, mul_zero]
    obtain ⟨k, hk, _⟩ := uiL q 7 v (by simpa using z)
    norm_num at hk
    rw [coeff_residue, ite_eq_left (show u % 128 = i by omega)]
  · symm
    apply Finset.sum_eq_zero
    rintro ⟨u, v⟩ mem
    have eq : u + v = n := Finset.mem_antidiagonal.mp mem
    dsimp only
    by_cases z : (q ^ 128).coeff v = 0
    · rw [z, mul_zero]
    obtain ⟨k, hk, _⟩ := uiL q 7 v (by simpa using z)
    norm_num at hk
    rw [coeff_residue, ite_eq_right (show u % 128 ≠ i by omega), zero_mul]

private theorem uDH5 [PerfectRing F 2] (i : ℕ) (p : F[X]) :
    ∃ q : F[X], residue 128 i p = Polynomial.X ^ i * q ^ 128 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ea⟩ := hp
    obtain ⟨b, eb⟩ := hq
    exact ⟨a + b, by rw [residue_add, ea, eb, show (128 : ℕ) = 2 ^ 7 by decide, add_pow_char_pow _ _ 2, mul_add]⟩
  | monomial n c =>
    by_cases eq : n % 128 = i
    · have h : residue 128 i (monomial n c) = monomial n c := by
        ext j
        by_cases k : n = j
        · subst j; simp [coeff_residue, eq]
        · simp [coeff_residue, coeff_monomial, k]
      let z := ((frobeniusEquiv F 2).symm^[7]) c
      have d : z ^ 128 = c := iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 7
      refine ⟨C z * Polynomial.X ^ (n / 128), ?_⟩
      rw [h, ← C_mul_X_pow_eq_monomial, mul_pow, ← map_pow, d, ← pow_mul, mul_left_comm, ← pow_add,
        show i + n / 128 * 128 = n by omega]
    · refine ⟨0, ?_⟩
      rw [zero_pow (by decide : (128 : ℕ) ≠ 0), mul_zero]
      ext j
      by_cases k : n = j
      · subst j; simp [coeff_residue, eq]
      · simp [coeff_residue, coeff_monomial, k]

theorem u8h [PerfectRing F 2] (i : ℕ) (p : F[X]) :
    ∃ q : F[X], residue 128 i p = Polynomial.X ^ i * q ^ 128 ∧ 128 * q.natDegree ≤ p.natDegree := by
  obtain ⟨q, e⟩ := uDH5 i p
  refine ⟨q, e, ?_⟩
  by_cases zero : q = 0
  · simp [zero]
  have bound : (residue 128 i p).natDegree ≤ p.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    simp [coeff_residue, coeff_eq_zero_of_natDegree_lt hj]
  rw [e, natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
    natDegree_X_pow, natDegree_pow] at bound
  omega

private theorem uBCP {A2 A1 C0 W p h a2 a1 c0 w : F[X]} {i : ℕ}
    (e : A2 * (h ^ 2) ^ 128 + A1 * h ^ 128 + C0 = W * p ^ 128)
    (ea2 : residue 128 i A2 = Polynomial.X ^ i * a2 ^ 128)
    (ea1 : residue 128 i A1 = Polynomial.X ^ i * a1 ^ 128)
    (ec0 : residue 128 i C0 = Polynomial.X ^ i * c0 ^ 128)
    (ew : residue 128 i W = Polynomial.X ^ i * w ^ 128) :
    a2 * h ^ 2 + a1 * h + c0 = w * p := by
  have sm := congrArg (residue 128 i) e
  rw [residue_add, residue_add, uAeP, uAeP, uAeP,
    ea2, ea1, ec0, ew, mul_assoc, mul_assoc, mul_assoc, ← mul_add, ← mul_add] at sm
  have s := mul_left_cancel₀ (pow_ne_zero i (X_ne_zero (R := F))) sm
  have r : a2 * h ^ 2 + a1 * h + c0 = w * p := by
    have pe : (a2 * h ^ 2 + a1 * h + c0) ^ (2 ^ 7) = (w * p) ^ (2 ^ 7) := by
      rw [add_pow_char_pow _ _ 2, add_pow_char_pow _ _ 2, mul_pow, mul_pow, mul_pow]
      exact s
    have z : (a2 * h ^ 2 + a1 * h + c0 - w * p) ^ (2 ^ 7) = 0 := by
      rw [sub_pow_char_pow _ _ 7, pe, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero z)
  exact r

private theorem uDAV [PerfectRing F 2] (η : BF64 →+* F)
    {A2 A1 A0 B2 B1 B0 W p e U : F[X]}
    (dA2 : A2.natDegree ≤ 1980) (dA1 : A1.natDegree ≤ 1980) (dA0 : A0.natDegree ≤ 1980)
    (dB2 : B2.natDegree ≤ 1980) (dB1 : B1.natDegree ≤ 1980) (dB0 : B0.natDegree ≤ 1980)
    (lo : 20608 ≤ U.natDegree) (wn : W ≠ 0) (cp:IsCoprime e p)
    (hi:U.natDegree≤25408) (top:U.natDegree=max (128*e.natDegree+64) (128*p.natDegree))
    (e1 : A2 * (linear η high5) ^ 2 + A1 * linear η high5 + A0 = W * e ^ 128)
    (e2 : B2 * (linear η high5) ^ 2 + B1 * linear η high5 + B0 = W * U)
    (eu : U = linear η low5 * e ^ 128 + p ^ 128)
    : False := by
  let y := linear η base52
  let h := linear η top52
  let l := linear η low5
  have dy : y.natDegree ≤ 64 := ujC η base52 6 (by decide)
  have dh : h.natDegree = 128 := udv η top52 7 (by decide) (by decide +kernel)
  have dl : l.natDegree ≤ 64 := ujC η low5 6 (by decide)
  have h2F : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  have hHi2 : (linear η high5) ^ 2 = y ^ 2 + (h ^ 2) ^ 128 := by
    rw [ukN.split η, add_pow_char]; ring
  let C0 := A0 + A1 * y + A2 * y ^ 2
  let B2' := B2 + l * A2
  let B1' := B1 + l * A1
  let D0 := B0 + l * A0 + B1' * y + B2' * y ^ 2
  have dC0 : C0.natDegree ≤ 2108 := by
    apply (natDegree_add_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le (by omega) ?_)) ?_
    · exact natDegree_mul_le.trans (by omega)
    · exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
  have dB2' : B2'.natDegree ≤ 2044 :=
    (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
  have dB1' : B1'.natDegree ≤ 2044 :=
    (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
  have dD0 : D0.natDegree ≤ 2172 := by
    apply (natDegree_add_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
    · exact (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
    · exact natDegree_mul_le.trans (by omega)
    · exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
  have eq1 : A2 * (h ^ 2) ^ 128 + A1 * h ^ 128 + C0 = W * e ^ 128 := by
    rw [hHi2, ukN.split η] at e1
    unfold C0; change A2 * (y ^ 2 + (h ^ 2) ^ 128) + A1 * (y + h ^ 128) + A0 = W * e ^ 128 at e1
    linear_combination e1
  have eq2 : B2' * (h ^ 2) ^ 128 + B1' * h ^ 128 + D0 = W * p ^ 128 := by
    rw [hHi2, ukN.split η, eu] at e2
    change B2 * (y ^ 2 + (h ^ 2) ^ 128) + B1 * (y + h ^ 128) + B0 = W * (l * e ^ 128 + p ^ 128) at e2
    unfold B2' B1' D0
    linear_combination e2 + l * eq1 + (l * W * e ^ 128) * h2F
  let i:=W.natDegree%128
  obtain ⟨a,ea,da⟩:=u8h i A2
  obtain ⟨b,eb,db⟩:=u8h i A1
  obtain ⟨c,ec,dc⟩:=u8h i C0
  obtain ⟨A,eA,dA⟩:=u8h i B2'
  obtain ⟨B,eB,dB⟩:=u8h i B1'
  obtain ⟨D,eD,dD⟩:=u8h i D0
  obtain ⟨w,ew,dw⟩:=u8h i W
  have nz:w≠0:=by
    intro z
    have topW:W.coeff W.natDegree≠0:=leadingCoeff_ne_zero.mpr wn
    have same:(residue 128 i W).coeff W.natDegree=W.coeff W.natDegree:=by
      rw[coeff_residue,ite_eq_left rfl]
    rw[ew,z,zero_pow (by decide : (128:ℕ)≠0),mul_zero,coeff_zero] at same
    exact topW same.symm
  have u:=uBCP eq1 ea eb ec ew
  have v:=uBCP eq2 eA eB eD ew
  obtain ge|gp:=le_total p.natDegree e.natDegree
  ·exact uA85 cp nz (by omega) (by omega) ge (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) dh u v
  exact uA85 cp.symm nz (by omega) (by omega) gp (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) dh v u
variable {S : Source F} {p : F[X]} (η : BF64 →+* F)
local notation "Hi" => linear η high5
local notation "Lo" => linear η low5
attribute [local irreducible] linear

private theorem uAib [PerfectRing F 2] (f : Frame S 128 16384 Hi Lo p)
    (lo : 20608 ≤ S.U.natDegree) (de : S.e.natDegree ≤ 198) (dp : p.natDegree ≤ 198)
    (hi : S.U.natDegree ≤ 25408)
    {A2 A1 A0 B2 B1 B0 : F[X]}
    (dA2 : A2.natDegree ≤ 1980) (dA1 : A1.natDegree ≤ 1980) (dA0 : A0.natDegree ≤ 1980)
    (dB2 : B2.natDegree ≤ 1980) (dB1 : B1.natDegree ≤ 1980) (dB0 : B0.natDegree ≤ 1980)
    (eq : (A2 * Hi ^ 2 + A1 * Hi + A0) * S.U = (B2 * Hi ^ 2 + B1 * Hi + B0) * S.e ^ S.ℓ) :
    A2 = 0 ∧ A1 = 0 ∧ A0 = 0 ∧ B2 = 0 ∧ B1 = 0 ∧ B0 = 0 := by
  have ex : S.e ^ S.ℓ ∣ A2 * Hi ^ 2 + A1 * Hi + A0 :=
    f.redU.symm.dvd_of_dvd_mul_right ⟨B2 * Hi ^ 2 + B1 * Hi + B0, by rw [eq, mul_comm]⟩
  obtain ⟨W, hw⟩ := ex
  rw [mul_comm (S.e ^ S.ℓ)] at hw
  have hx : B2 * Hi ^ 2 + B1 * Hi + B0 = W * S.U := by
    apply mul_right_cancel₀ (pow_ne_zero S.ℓ f.en)
    rw [← eq, hw]; ring
  have dh : (Hi).natDegree = 16384 := udv η high5 14 uhw.1 uhw.2
  have nh : Hi ≠ 0 := by intro z; rw [z, natDegree_zero] at dh; omega
  by_cases wn : W = 0
  · have low (a2 a1 a0 : F[X]) (d2 : a2.natDegree ≤ 1980) (d1 : a1.natDegree ≤ 1980) (d0 : a0.natDegree ≤ 1980)
        (he : a2 * Hi ^ 2 + a1 * Hi + a0 = 0) : a2 = 0 ∧ a1 = 0 ∧ a0 = 0 := by
      have ha2 : a2 = 0 := by
        by_contra nz
        have top : 32768 ≤ (a2 * Hi ^ 2).natDegree := by
          rw [natDegree_mul nz (pow_ne_zero 2 nh), natDegree_pow, dh]; omega
        have rest : (a1 * Hi + a0).natDegree ≤ 18364 :=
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
  have cop:IsCoprime S.e p:=by
    obtain ⟨u,v,eq⟩:=f.red
    rw[f.ej] at eq
    refine ⟨u*Hi+v,u,?_⟩
    linear_combination eq
  exact False.elim (uDAV η dA2 dA1 dA0 dB2 dB1 dB0 lo wn cop hi f.top hw hx
    (by rw [f.eu, f.len]))

theorem uC8x [PerfectRing F 2] (f : Frame S 128 16384 Hi Lo p)
    (lo : 20992 ≤ S.U.natDegree) (hi : S.U.natDegree < 25088) :
    Cut S ((32768 + S.U.natDegree + 10 * (S.U.natDegree / 128)) / 5) := by
  let c := S.U.natDegree / 128
  have t := f.top
  have cm : c ≤ 195 := by unfold c; omega
  have dc : max S.e.natDegree p.natDegree ≤ c := by unfold c;omega
  have de : S.e.natDegree ≤ 195 := by omega
  have dp : p.natDegree ≤ 195 := by omega
  have dh : (Hi).natDegree = 16384 := udv η high5 14 uhw.1 uhw.2
  have ax := f.u4e dh (by decide) c dc
  by_contra no
  obtain ⟨_, _, pu, pv⟩ := f.pack le_rfl
  let B (z : Fin 3 × Bool × Fin (10*c+1)) : F[X] :=
    Hi ^ z.1.val * pick S.U (S.e ^ S.ℓ) z.2.1 * Polynomial.X ^ z.2.2.val
  have pk (z) : Packed S 2 S.ℓ (2 * c + 10*c) (B z) := by
    have p1 : Packed S 2 0 (2 * c) (Hi ^ z.1.val) := by
      have q := (ax.1.pow (2 - z.1.val)).mul (ax.2.pow z.1.val)
      have hz : z.1.val ≤ 2 := by omega
      rw [one_pow, one_mul, mul_one, mul_one, mul_zero, mul_zero, zero_add,
        ← add_mul, Nat.sub_add_cancel hz] at q
      exact q
    have b : Packed S 0 S.ℓ 0 (pick S.U (S.e ^ S.ℓ) z.2.1) := by unfold pick; split; exact pu; exact pv
    simpa [B] using ((p1.mul b).shift z.2.2.val).raise (by omega)
  have top (z) : (B z).natDegree ≤ 32768 + S.U.natDegree + 10*c := by
    apply natDegree_mul_le.trans
    apply Nat.add_le_add
    · apply natDegree_mul_le.trans
      refine Nat.add_le_add ?_ ?_
      · rw [natDegree_pow, dh]; have := z.1.isLt; omega
      · unfold pick; split
        · exact le_rfl
        · rw [natDegree_pow, f.len]; omega
    · rw [natDegree_X_pow]; have := z.2.2.isLt; omega
  have ind (w : Fin 3 × Bool × Fin (10*c+1) → F) (hn : w ≠ 0) : (∑ z, C (w z) * B z) ≠ 0 := by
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
    have rd (i : Fin 3) (j : Bool) : (r i j).natDegree ≤ 1980 := (row_deg _).trans (by omega)
    have h2F : (2 : F[X]) = 0 := CharTwo.two_eq_zero
    obtain ⟨a2, a1, a0, b2, b1, b0⟩ := uAib η f (by omega) (by omega) (by omega) (by omega)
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


theorem uC8x75 [PerfectRing F 2] (f : Frame S 128 16384 Hi Lo p)
    (lo : 20608 ≤ S.U.natDegree) (hi : S.U.natDegree ≤ 25408) :
    Cut S ((32768 + S.U.natDegree + 10 * (S.U.natDegree / 128)) / 5) := by
  let c := S.U.natDegree / 128
  have t := f.top
  have cm : c ≤ 198 := by unfold c; omega
  have dc : max S.e.natDegree p.natDegree ≤ c := by unfold c;omega
  have de : S.e.natDegree ≤ 198 := by omega
  have dp : p.natDegree ≤ 198 := by omega
  have dh : (Hi).natDegree = 16384 := udv η high5 14 uhw.1 uhw.2
  have ax := f.u4e dh (by decide) c dc
  by_contra no
  obtain ⟨_, _, pu, pv⟩ := f.pack le_rfl
  let B (z : Fin 3 × Bool × Fin (10*c+1)) : F[X] :=
    Hi ^ z.1.val * pick S.U (S.e ^ S.ℓ) z.2.1 * Polynomial.X ^ z.2.2.val
  have pk (z) : Packed S 2 S.ℓ (2 * c + 10*c) (B z) := by
    have p1 : Packed S 2 0 (2 * c) (Hi ^ z.1.val) := by
      have q := (ax.1.pow (2 - z.1.val)).mul (ax.2.pow z.1.val)
      have hz : z.1.val ≤ 2 := by omega
      rw [one_pow, one_mul, mul_one, mul_one, mul_zero, mul_zero, zero_add,
        ← add_mul, Nat.sub_add_cancel hz] at q
      exact q
    have b : Packed S 0 S.ℓ 0 (pick S.U (S.e ^ S.ℓ) z.2.1) := by unfold pick; split; exact pu; exact pv
    simpa [B] using ((p1.mul b).shift z.2.2.val).raise (by omega)
  have top (z) : (B z).natDegree ≤ 32768 + S.U.natDegree + 10*c := by
    apply natDegree_mul_le.trans
    apply Nat.add_le_add
    · apply natDegree_mul_le.trans
      refine Nat.add_le_add ?_ ?_
      · rw [natDegree_pow, dh]; have := z.1.isLt; omega
      · unfold pick; split
        · exact le_rfl
        · rw [natDegree_pow, f.len]; omega
    · rw [natDegree_X_pow]; have := z.2.2.isLt; omega
  have ind (w : Fin 3 × Bool × Fin (10*c+1) → F) (hn : w ≠ 0) : (∑ z, C (w z) * B z) ≠ 0 := by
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
    have rd (i : Fin 3) (j : Bool) : (r i j).natDegree ≤ 1980 := (row_deg _).trans (by omega)
    have h2F : (2 : F[X]) = 0 := CharTwo.two_eq_zero
    obtain ⟨a2, a1, a0, b2, b1, b0⟩ := uAib η f lo de dp hi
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


private theorem lead74_hi {a b c h:F[X]} (an:a≠0)
 (db:b.natDegree≤17) (dc:c.natDegree≤17) (dh:h.natDegree=128):
 (a*h^2+b*h+c).natDegree=a.natDegree+256:=by
 have hn:h≠0:=uAVm (by omega)
 have d0:=natDegree_mul an (pow_ne_zero 2 hn)
 rw[natDegree_pow,dh] at d0
 have d1:(b*h).natDegree≤145:=natDegree_mul_le.trans (by omega)
 rw[add_assoc,natDegree_add_eq_left_of_natDegree_lt ((natDegree_add_le _ _).trans_lt (by omega))]
 omega


private theorem uA85_hi {a b c A B D h w e p:F[X]}
 (cp:IsCoprime e p) (wn:w≠0)
 (lo:163≤e.natDegree) (hi:e.natDegree≤204) (cmp:p.natDegree≤e.natDegree)
 (da:a.natDegree≤17) (db:b.natDegree≤17) (dc:c.natDegree≤17)
 (dA:A.natDegree≤17) (dB:B.natDegree≤17) (dD:D.natDegree≤17)
 (dh:h.natDegree=128)
 (eq:a*h^2+b*h+c=w*e) (eq':A*h^2+B*h+D=w*p):False:=by
 have en:e≠0:=uAVm (by omega)
 have an:a≠0:=by
  intro z
  have t:=(natDegree_add_le (b*h) c).trans (max_le (natDegree_mul_le.trans
    (show b.natDegree+h.natDegree≤145 by omega)) (by omega))
  rw[z,zero_mul,zero_add] at eq
  rw[eq,natDegree_mul wn en] at t;omega
 have sz:=lead74_hi an db dc dh
 rw[eq,natDegree_mul wn en] at sz
 have lead:A.natDegree≤a.natDegree:=by
  by_cases z:A=0
  ·simp [z]
  have v:=lead74_hi z dB dD dh
  rw[eq'] at v
  have t:=natDegree_mul_le (p:=w) (q:=p)
  omega
 let M:=a*B-A*b
 let N:=a*D-A*c
 let Q:=b*D-B*c
 have dm:M.natDegree≤a.natDegree+17:=(natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 have dn:N.natDegree≤a.natDegree+17:=(natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 have dq:Q.natDegree≤34:=(natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 have r:M*h+N=w*(a*p-A*e):=by
  unfold M N;linear_combination a*eq'-A*eq
 have t:N*h+Q=w*((a*h+b)*p-(A*h+B)*e):=by
  unfold N Q;linear_combination (a*h+b)*eq'-(A*h+B)*eq
 have det:M*Q=N^2:=by
  by_contra ne
  have sub:w∣M*Q-N^2:=⟨M*((a*h+b)*p-(A*h+B)*e)-N*(a*p-A*e),by linear_combination M*t-N*r⟩
  have sz0:=natDegree_le_of_dvd sub (sub_ne_zero.mpr ne)
  have cap:(M*Q-N^2).natDegree≤a.natDegree+51:=(natDegree_sub_le _ _).trans
   (max_le (natDegree_mul_le.trans (by omega)) (by rw[natDegree_pow];omega))
  omega
 have mn:M≠0:=by
  intro z
  rw[z,zero_mul] at det
  rw[z,zero_mul,zero_add,eq_zero_of_pow_eq_zero det.symm] at r
  have u:=(mul_eq_zero.mp r.symm).resolve_left wn
  have dv:e∣a:=cp.dvd_of_dvd_mul_right ⟨A,by rw[sub_eq_zero.mp u,mul_comm]⟩
  have:=natDegree_le_of_dvd dv an
  omega
 let U:=M*(a*h+b)-N*a
 let V:=M*(A*h+B)-N*A
 have rel:p*U=e*V:=by
  apply mul_left_cancel₀ wn
  unfold U V
  linear_combination det-M*t+N*r
 have un:U≠0:=by
  intro z
  have hn:h≠0:=uAVm (by omega)
  have d:=natDegree_mul an hn
  have hd:=natDegree_add_eq_left_of_natDegree_lt (show b.natDegree<(a*h).natDegree by omega)
  have nz:a*h+b≠0:=uAVm (by omega)
  have d0:=natDegree_mul mn nz
  have dn0:=natDegree_mul_le (p:=N) (q:=a)
  rw[sub_eq_zero.mp z] at d0
  omega
 let X₀:=M*(a*h+b)^2+Q*a^2
 let X₁:=M*(A*h+B)^2+Q*A^2
 have two:(2:F[X])=0:=CharTwo.two_eq_zero
 have sq0:U^2=M*X₀:=by
  unfold U X₀
  rw[sub_sq,two,zero_mul,zero_mul,sub_zero,mul_pow N a,←det];ring
 have sq1:V^2=M*X₁:=by
  unfold V X₁
  rw[sub_sq,two,zero_mul,zero_mul,sub_zero,mul_pow N A,←det];ring
 have nz:X₀≠0:=by intro q;apply pow_ne_zero 2 un;rw[sq0,q,mul_zero]
 have cross:p^2*X₀=e^2*X₁:=by
  apply mul_left_cancel₀ mn
  rw[mul_left_comm,←sq0,mul_left_comm M,←sq1,←mul_pow,←mul_pow,rel]
 have pc:IsCoprime (e^2) (p^2):=IsCoprime.pow cp
 have div:e^2∣X₀:=pc.dvd_of_dvd_mul_left ⟨X₁,cross⟩
 have bound:=natDegree_le_of_dvd div nz
 rw[natDegree_pow] at bound
 have row:(a*h+b).natDegree≤145:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 have cap:X₀.natDegree≤324:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans (by rw[natDegree_pow];omega))
   (natDegree_mul_le.trans (by rw[natDegree_pow];omega)))
 omega


private theorem uDAV_hi [PerfectRing F 2] (η : BF64 →+* F)
    {A2 A1 A0 B2 B1 B0 W p e U : F[X]}
    (dA2 : A2.natDegree ≤ 2040) (dA1 : A1.natDegree ≤ 2040) (dA0 : A0.natDegree ≤ 2040)
    (dB2 : B2.natDegree ≤ 2040) (dB1 : B1.natDegree ≤ 2040) (dB0 : B0.natDegree ≤ 2040)
    (lo : 20864 ≤ U.natDegree) (wn : W ≠ 0) (cp:IsCoprime e p)
    (hi:U.natDegree≤26239) (top:U.natDegree=max (128*e.natDegree+64) (128*p.natDegree))
    (e1 : A2 * (linear η high5) ^ 2 + A1 * linear η high5 + A0 = W * e ^ 128)
    (e2 : B2 * (linear η high5) ^ 2 + B1 * linear η high5 + B0 = W * U)
    (eu : U = linear η low5 * e ^ 128 + p ^ 128)
    : False := by
  let y := linear η base52
  let h := linear η top52
  let l := linear η low5
  have dy : y.natDegree ≤ 64 := ujC η base52 6 (by decide)
  have dh : h.natDegree = 128 := udv η top52 7 (by decide) (by decide +kernel)
  have dl : l.natDegree ≤ 64 := ujC η low5 6 (by decide)
  have h2F : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  have hHi2 : (linear η high5) ^ 2 = y ^ 2 + (h ^ 2) ^ 128 := by
    rw [ukN.split η, add_pow_char]; ring
  let C0 := A0 + A1 * y + A2 * y ^ 2
  let B2' := B2 + l * A2
  let B1' := B1 + l * A1
  let D0 := B0 + l * A0 + B1' * y + B2' * y ^ 2
  have dC0 : C0.natDegree ≤ 2168 := by
    apply (natDegree_add_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le (by omega) ?_)) ?_
    · exact natDegree_mul_le.trans (by omega)
    · exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
  have dB2' : B2'.natDegree ≤ 2104 :=
    (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
  have dB1' : B1'.natDegree ≤ 2104 :=
    (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
  have dD0 : D0.natDegree ≤ 2232 := by
    apply (natDegree_add_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
    · exact (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
    · exact natDegree_mul_le.trans (by omega)
    · exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
  have eq1 : A2 * (h ^ 2) ^ 128 + A1 * h ^ 128 + C0 = W * e ^ 128 := by
    rw [hHi2, ukN.split η] at e1
    unfold C0; change A2 * (y ^ 2 + (h ^ 2) ^ 128) + A1 * (y + h ^ 128) + A0 = W * e ^ 128 at e1
    linear_combination e1
  have eq2 : B2' * (h ^ 2) ^ 128 + B1' * h ^ 128 + D0 = W * p ^ 128 := by
    rw [hHi2, ukN.split η, eu] at e2
    change B2 * (y ^ 2 + (h ^ 2) ^ 128) + B1 * (y + h ^ 128) + B0 = W * (l * e ^ 128 + p ^ 128) at e2
    unfold B2' B1' D0
    linear_combination e2 + l * eq1 + (l * W * e ^ 128) * h2F
  let i:=W.natDegree%128
  obtain ⟨a,ea,da⟩:=u8h i A2
  obtain ⟨b,eb,db⟩:=u8h i A1
  obtain ⟨c,ec,dc⟩:=u8h i C0
  obtain ⟨A,eA,dA⟩:=u8h i B2'
  obtain ⟨B,eB,dB⟩:=u8h i B1'
  obtain ⟨D,eD,dD⟩:=u8h i D0
  obtain ⟨w,ew,dw⟩:=u8h i W
  have nz:w≠0:=by
    intro z
    have topW:W.coeff W.natDegree≠0:=leadingCoeff_ne_zero.mpr wn
    have same:(residue 128 i W).coeff W.natDegree=W.coeff W.natDegree:=by
      rw[coeff_residue,ite_eq_left rfl]
    rw[ew,z,zero_pow (by decide : (128:ℕ)≠0),mul_zero,coeff_zero] at same
    exact topW same.symm
  have u:=uBCP eq1 ea eb ec ew
  have v:=uBCP eq2 eA eB eD ew
  obtain ge|gp:=le_total p.natDegree e.natDegree
  ·exact uA85_hi cp nz (by omega) (by omega) ge (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) dh u v
  exact uA85_hi cp.symm nz (by omega) (by omega) gp (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) dh v u


private theorem uAib_hi [PerfectRing F 2] (f : Frame S 128 16384 Hi Lo p)
    (lo : 20864 ≤ S.U.natDegree) (de : S.e.natDegree ≤ 204) (dp : p.natDegree ≤ 204)
    (hi : S.U.natDegree ≤ 26239)
    {A2 A1 A0 B2 B1 B0 : F[X]}
    (dA2 : A2.natDegree ≤ 2040) (dA1 : A1.natDegree ≤ 2040) (dA0 : A0.natDegree ≤ 2040)
    (dB2 : B2.natDegree ≤ 2040) (dB1 : B1.natDegree ≤ 2040) (dB0 : B0.natDegree ≤ 2040)
    (eq : (A2 * Hi ^ 2 + A1 * Hi + A0) * S.U = (B2 * Hi ^ 2 + B1 * Hi + B0) * S.e ^ S.ℓ) :
    A2 = 0 ∧ A1 = 0 ∧ A0 = 0 ∧ B2 = 0 ∧ B1 = 0 ∧ B0 = 0 := by
  have ex : S.e ^ S.ℓ ∣ A2 * Hi ^ 2 + A1 * Hi + A0 :=
    f.redU.symm.dvd_of_dvd_mul_right ⟨B2 * Hi ^ 2 + B1 * Hi + B0, by rw [eq, mul_comm]⟩
  obtain ⟨W, hw⟩ := ex
  rw [mul_comm (S.e ^ S.ℓ)] at hw
  have hx : B2 * Hi ^ 2 + B1 * Hi + B0 = W * S.U := by
    apply mul_right_cancel₀ (pow_ne_zero S.ℓ f.en)
    rw [← eq, hw]; ring
  have dh : (Hi).natDegree = 16384 := udv η high5 14 uhw.1 uhw.2
  have nh : Hi ≠ 0 := by intro z; rw [z, natDegree_zero] at dh; omega
  by_cases wn : W = 0
  · have low (a2 a1 a0 : F[X]) (d2 : a2.natDegree ≤ 2040) (d1 : a1.natDegree ≤ 2040) (d0 : a0.natDegree ≤ 2040)
        (he : a2 * Hi ^ 2 + a1 * Hi + a0 = 0) : a2 = 0 ∧ a1 = 0 ∧ a0 = 0 := by
      have ha2 : a2 = 0 := by
        by_contra nz
        have top : 32768 ≤ (a2 * Hi ^ 2).natDegree := by
          rw [natDegree_mul nz (pow_ne_zero 2 nh), natDegree_pow, dh]; omega
        have rest : (a1 * Hi + a0).natDegree ≤ 18424 :=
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
  have cop:IsCoprime S.e p:=by
    obtain ⟨u,v,eq⟩:=f.red
    rw[f.ej] at eq
    refine ⟨u*Hi+v,u,?_⟩
    linear_combination eq
  exact False.elim (uDAV_hi η dA2 dA1 dA0 dB2 dB1 dB0 lo wn cop hi f.top hw hx
    (by rw [f.eu, f.len]))



theorem uC8x75_hi [PerfectRing F 2] (f : Frame S 128 16384 Hi Lo p)
    (lo : 20864 ≤ S.U.natDegree) (hi : S.U.natDegree ≤ 26239) :
    Cut S ((32768 + S.U.natDegree + 10 * (S.U.natDegree / 128)) / 5) := by
  let c := S.U.natDegree / 128
  have t := f.top
  have cm : c ≤ 204 := by unfold c; omega
  have dc : max S.e.natDegree p.natDegree ≤ c := by unfold c;omega
  have de : S.e.natDegree ≤ 204 := by omega
  have dp : p.natDegree ≤ 204 := by omega
  have dh : (Hi).natDegree = 16384 := udv η high5 14 uhw.1 uhw.2
  have ax := f.u4e dh (by decide) c dc
  by_contra no
  obtain ⟨_, _, pu, pv⟩ := f.pack le_rfl
  let B (z : Fin 3 × Bool × Fin (10*c+1)) : F[X] :=
    Hi ^ z.1.val * pick S.U (S.e ^ S.ℓ) z.2.1 * Polynomial.X ^ z.2.2.val
  have pk (z) : Packed S 2 S.ℓ (2 * c + 10*c) (B z) := by
    have p1 : Packed S 2 0 (2 * c) (Hi ^ z.1.val) := by
      have q := (ax.1.pow (2 - z.1.val)).mul (ax.2.pow z.1.val)
      have hz : z.1.val ≤ 2 := by omega
      rw [one_pow, one_mul, mul_one, mul_one, mul_zero, mul_zero, zero_add,
        ← add_mul, Nat.sub_add_cancel hz] at q
      exact q
    have b : Packed S 0 S.ℓ 0 (pick S.U (S.e ^ S.ℓ) z.2.1) := by unfold pick; split; exact pu; exact pv
    simpa [B] using ((p1.mul b).shift z.2.2.val).raise (by omega)
  have top (z) : (B z).natDegree ≤ 32768 + S.U.natDegree + 10*c := by
    apply natDegree_mul_le.trans
    apply Nat.add_le_add
    · apply natDegree_mul_le.trans
      refine Nat.add_le_add ?_ ?_
      · rw [natDegree_pow, dh]; have := z.1.isLt; omega
      · unfold pick; split
        · exact le_rfl
        · rw [natDegree_pow, f.len]; omega
    · rw [natDegree_X_pow]; have := z.2.2.isLt; omega
  have ind (w : Fin 3 × Bool × Fin (10*c+1) → F) (hn : w ≠ 0) : (∑ z, C (w z) * B z) ≠ 0 := by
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
    have rd (i : Fin 3) (j : Bool) : (r i j).natDegree ≤ 2040 := (row_deg _).trans (by omega)
    have h2F : (2 : F[X]) = 0 := CharTwo.two_eq_zero
    obtain ⟨a2, a1, a0, b2, b1, b0⟩ := uAib_hi η f lo de dp hi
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

end
end ProximityPrize.SubmissionBinaryLower.ucG.uAoE
