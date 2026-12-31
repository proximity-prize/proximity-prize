import ProximityPrize.SubmissionBinaryLower.NarrowPrefix67
import ProximityPrize.SubmissionBinaryLower.Joint32Lift71
import ProximityPrize.SubmissionBinaryLower.HighLayer71
import ProximityPrize.SubmissionBinaryLower.CubeLayer71
import ProximityPrize.SubmissionBinaryLower.MassCancelG69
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
      rw [h, ← C_mul_X_pow_eq_monomial, mul_pow, ← map_pow, d, ← pow_mul, mul_left_comm, ← pow_add,
        show i + n / 256 * 256 = n by omega]
    · refine ⟨0, ?_⟩
      rw [zero_pow (by decide : (256 : ℕ) ≠ 0), mul_zero]
      ext j
      by_cases k : n = j
      · subst j; simp [coeff_residue, eq]
      · simp [coeff_residue, coeff_monomial, k]


private def project (i : ℕ) (p : F[X][X]) : F[X][X] :=
 AddMonoidAlgebra.ofCoeff (p.coeff.filter (fun n => n % 256 = i))

private theorem uAWW (i : ℕ) (p : F[X][X]) (n : ℕ) :
 (project i p).coeff n = if n % 256 = i then p.coeff n else 0 := by
 rw [project,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]

private theorem uAkl (i : ℕ) (p q : F[X][X]) :
 project i (p+q) = project i p + project i q := by
 ext n
 simp only [uAWW,coeff_add]
 split_ifs <;> simp

private theorem uBCQ (i : ℕ) (a : F[X]) (p : F[X][X]) :
 project i (C a*p) = C a*project i p := by
 ext n
 simp only [uAWW,coeff_C_mul]
 split_ifs <;> simp

private theorem uDAP (i : ℕ) (p : F[X][X]) :
 project i (X^256*p) = X^256*project i p := by
 ext n
 simp only [uAWW,coeff_X_pow_mul']
 split_ifs <;> simp <;> omega

private theorem uBCS (i : ℕ) {p : F[X][X]} (dv : (X+C X)^256 ∣ p) :
 (project i p).eval X = 0 := by
 obtain ⟨v,rfl⟩ := dv
 rw [show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,show (2:ℕ)^8=256 by decide,
  add_mul, ← map_pow,uAkl,uDAP,uBCQ]
 simp [CharTwo.add_self_eq_zero]

private theorem uBCR (i : ℕ) (p a : F[X]) :
 (project i (C a * here p)).eval X = a * residue 256 i p := by
 have eq : project i (here p) = here (residue 256 i p) := by
  ext n
  simp only [uAWW,here, coeff_map,coeff_residue]
  split_ifs <;>simp
 rw [uBCQ,eq,eval_mul,eval_C,here,eval_map,eval₂_C_X]

private theorem swapHere (p : F[X]) : Bivariate.swap (here p) = C p := by
 induction p using Polynomial.induction_on' with
 | add p q hp hq => simp only [here,Polynomial.map_add,map_add] at *;rw [hp,hq]
 | monomial j x =>
   rw [← C_mul_X_pow_eq_monomial]
   simp only [here,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
     map_mul,map_pow,Bivariate.swap_C_C,Bivariate.swap_Y]

private theorem swapStep (p : F[X]) : Bivariate.swap (step p) = step p := by
 induction p using Polynomial.induction_on' with
 | add p q hp hq => simp only [step,here,Polynomial.map_add,add_comp,map_add] at *;rw [hp,hq]
 | monomial j x =>
   rw [← C_mul_X_pow_eq_monomial]
   simp only [step,here,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
     mul_comp,C_comp,pow_comp,X_comp,map_mul,map_pow,map_add,Bivariate.swap_C_C,Bivariate.swap_Y,
     Bivariate.swap_C, add_comm]

private theorem swapCoeff (p : F[X][X]) (i j : ℕ) :
 ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
 induction p using Polynomial.induction_on' with
 | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
 | monomial n p =>
   induction p using Polynomial.induction_on' with
   | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
   | monomial m c =>
     rw [Bivariate.swap_monomial_monomial]
     by_cases hi : m = i <;> by_cases hj : n = j <;> simp [coeff_monomial,Finsupp.single_apply, *]

private theorem allShift {R : Finset F} (P : F[X][X])
 (small : (Bivariate.swap P).natDegree < R.card)
 (zero : ∀ x ∈ R, X^256 ∣ P.map (evalRingHom x)) :
 (X+C X)^256 ∣ taylorAlgHom X P := by
 have u : X^256 ∣ P := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  apply vanish_on _ R
  · apply lt_of_le_of_lt _ small
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [← swapCoeff, coeff_eq_zero_of_natDegree_lt hi, coeff_zero]
  · intro x hx
    have h := X_pow_dvd_iff.mp (zero x hx) j hj
    simpa using h
 simpa using _root_.map_dvd (taylorAlgHom X) u


variable {S : Source F} {p h l : F[X]}

private def loc (w : Fin 3 → Fin 3 → F[X]) (e p h l : F[X]) : F[X][X] :=
 ∑ i, ∑ j, step (w i j) * (C e*here h + C p)^i.val * C e^(2-i.val) * here l^j.val

private theorem loc_deg {w : Fin 3 → Fin 3 → F[X]} {e : F[X]} {k d : ℕ}
 (dw : ∀ i j,(w i j).natDegree ≤ k) (de : e.natDegree ≤ d) (dp : p.natDegree ≤ d) :
 (Bivariate.swap (loc w e p h l)).natDegree ≤ k+2*d := by
 simp only [loc,map_sum,map_mul,map_add,map_pow,swapStep,swapHere,Bivariate.swap_C]
 apply natDegree_sum_le_of_forall_le
 intro i _
 apply natDegree_sum_le_of_forall_le
 intro j _
 have m : (here e * C h + here p).natDegree ≤ d :=
  (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans
   (by rw [natDegree_C,add_zero]; exact (here_deg e).trans de)) ((here_deg p).trans dp))
 apply natDegree_mul_le.trans
 rw [natDegree_pow,natDegree_C,mul_zero,add_zero]
 apply natDegree_mul_le.trans
 rw [natDegree_pow]
 apply (Nat.add_le_add natDegree_mul_le (Nat.mul_le_mul_left _ ((here_deg e).trans de))).trans
 rw [natDegree_pow]
 apply (Nat.add_le_add_right (Nat.add_le_add ((step_deg _).trans (dw i j)) (Nat.mul_le_mul_left _ m)) _).trans
 rw [add_assoc,←add_mul,show i.val+(2-i.val)=2 by omega]

private theorem evalLoc {A : Type} [CommRing A] (σ : F →+* A) (x y : A)
 (w : Fin 3 → Fin 3 → F[X]) (e p h l : F[X]) :
 see σ y x (loc w e p h l) =
 ∑ i,∑ j,(w i j).eval₂ σ (x+y)*(e.eval₂ σ x*h.eval₂ σ y + p.eval₂ σ x)^i.val *
  (e.eval₂ σ x)^(2-i.val) * (l.eval₂ σ y)^j.val := by
 simp only [loc,map_sum,map_mul,map_add,map_pow,see_here,see_step,see_eval,add_comm]

private theorem loc_zero {w : Fin 3 → Fin 3 → F[X]} (f : Frame S 256 8192 h l p)
 (rel : (∑ i,∑ j,w i j * h^i.val * S.U^j.val * (S.e^256)^(2-j.val)) = 0)
 (x : F) (hx : S.J.eval x=0 ∧ S.U.eval x=0 ∧ S.e.eval x ≠0) :
 X^256 ∣ (loc w S.e p h l).map (evalRingHom x) := by
 let I:=Ideal.span ({(X:F[X])^256}:Set F[X])
 let A:=F[X] ⧸ I
 let q : F[X] →+* A:=Ideal.Quotient.mk I
 rw [← Ideal.mem_span_singleton,←Ideal.Quotient.eq_zero_iff_mem]
 change q _ = 0
 rcases subsingleton_or_nontrivial A with hs|ht
 ·exact Subsingleton.elim _ _
 letI : Nontrivial A:=ht
 let σ : F →+* A:=q.comp C
 let y := q X
 let a := σ x
 haveI : CharP A 2:=charP_of_injective_ringHom σ.injective 2
 have nil : y^(2^8)=0 := by
  unfold y
  rw [←map_pow]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have ev (t : F[X]) : t.eval₂ σ a = σ (t.eval x) := eval₂_at_apply _ _
 have hu : IsUnit (S.e.eval₂ σ a) := by rw [ev];exact (isUnit_iff_ne_zero.mpr hx.2.2).map σ
 have hj : S.e.eval₂ σ a*h.eval₂ σ a = p.eval₂ σ a := by
  have z : S.J.eval₂ σ a = 0 := by rw [ev,hx.1,map_zero]
  rw [f.ej,eval₂_add,eval₂_mul,mul_comm] at z
  simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
 have hh : S.e.eval₂ σ a*h.eval₂ σ y+p.eval₂ σ a = S.e.eval₂ σ a*h.eval₂ σ (a+y) := by
  rw [f.high A σ a y,←hj,mul_add,add_comm]
 have u : S.U.eval₂ σ (a+y) = l.eval₂ σ y * (S.e.eval₂ σ a)^256 := by
  have z : S.U.eval₂ σ a = 0 := by rw [ev,hx.2.1,map_zero]
  rw [f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow] at z
  rw [f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.low A σ a y,
    show (256:ℕ)=2^8 by decide,step_pow σ a y 8 nil, step_pow σ a y 8 nil]
  linear_combination z
 have evQ : (q.comp (mapRingHom (evalRingHom x))) =
  (see σ y a) := by
  ext <;> simp [see,σ,a,y]
 change (q.comp (mapRingHom (evalRingHom x))) (loc w S.e p h l) = 0
 rw [evQ]
 rw [evalLoc,hh]
 apply (hu.pow 512).mul_right_inj.mp
 rw [mul_zero]
 have vv := congrArg (eval₂RingHom σ (a+y)) rel
 simp only [map_zero,map_sum,map_mul,map_pow,coe_eval₂RingHom,u,
   show (256:ℕ)=2^8 by decide,step_pow σ a y 8 nil] at vv
 rw [← mul_zero ((S.e.eval₂ σ a)^2),←vv]
 simp only [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 rw [mul_pow,mul_pow]
 have ri := show i.val+(2-i.val)=2 by omega
 have rj := show j.val+(2-j.val)=2 by omega
 generalize (S.e.eval₂ σ a) = v
 have i2 : v^i.val * v^(2-i.val)=v^2 := by rw [←pow_add,ri]
 have j2 : (v^(2^8))^j.val * (v^(2^8))^(2-j.val)=v^512 := by rw [←pow_add,rj,←pow_mul];rfl
 linear_combination (w i j).eval₂ σ (a+y)*(h.eval₂ σ (a+y))^i.val*(l.eval₂ σ y)^j.val *
   (v^512*i2-v^2*j2)


private theorem undo (p : F[X]) :
 taylorAlgHom X (step p) = here p := by
 change taylor X (taylor X (here p)) = _
 rw [taylor_taylor,CharTwo.add_self_eq_zero,taylor_zero]

private theorem spread (p : F[X]) (add : AddPoly p) :
 taylorAlgHom X (here p) = C p + here p := by
 have a := add (F[X][X]) (C.comp C) (C X) X
 have b : eval₂RingHom ((C : F[X] →+* F[X][X]).comp C) (C X) =
   C.comp (RingHom.id F[X]) := by ext <;> simp
 have c : eval₂RingHom ((C : F[X] →+* F[X][X]).comp C) X = mapRingHom C := by ext <;> simp
 have d : eval₂RingHom ((C : F[X] →+* F[X][X]).comp C) (C X+X) =
   (taylorAlgHom X).toRingHom.comp (mapRingHom C) := by
  have et (v : F[X][X]) : (taylorAlgHom X) v = taylor X v := rfl
  ext <;> simp [et,taylor_apply,add_comm]
 exact (DFunLike.congr_fun d p).symm.trans (a.trans
  (congrArg₂ (· + ·) (DFunLike.congr_fun b p) (DFunLike.congr_fun c p)))


def Independent (e r L : F[X]) : Prop :=
 ∀ a b c d f g h i j : F[X],
  a^256*e^2 + b^256*r*e + c^256*r^2 + d^256*L*e^2 + f^256*L*r*e +
    g^256*L*r^2 + h^256*L^2*e^2 + i^256*L^2*r*e + j^256*L^2*r^2 = 0 →
  a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ f=0 ∧ g=0 ∧ h=0 ∧ i=0 ∧ j=0

private def expand (e r L a b c d f g h i j : F[X]) : F[X][X] :=
 C (e^2)*here a + C (r*e)*here b + C (r^2)*here c +
 C (L*e^2)*here d + C (L*r*e)*here f + C (L*r^2)*here g +
 C (L^2*e^2)*here h + C (L^2*r*e)*here i + C (L^2*r^2)*here j

private theorem kill [PerfectRing F 2] {e r L : F[X]} (ind : Independent e r L)
 (a b c d f g h i j : F[X])
 (van : (X+C X)^256 ∣ expand e r L a b c d f g h i j) :
 a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ f=0 ∧ g=0 ∧ h=0 ∧ i=0 ∧ j=0 := by
 have pass (t : ℕ) :
   residue 256 t a = 0 ∧ residue 256 t b = 0 ∧ residue 256 t c = 0 ∧
   residue 256 t d = 0 ∧ residue 256 t f = 0 ∧ residue 256 t g = 0 ∧
   residue 256 t h = 0 ∧ residue 256 t i = 0 ∧ residue 256 t j = 0 := by
  have z := uBCS t van
  simp only [expand,uAkl,eval_add,uBCR] at z
  obtain ⟨a',ha⟩ := uq5 t a
  obtain ⟨b',hb⟩ := uq5 t b
  obtain ⟨c',hc⟩ := uq5 t c
  obtain ⟨d',hd⟩ := uq5 t d
  obtain ⟨f',hf⟩ := uq5 t f
  obtain ⟨g',hg⟩ := uq5 t g
  obtain ⟨h',hh⟩ := uq5 t h
  obtain ⟨i',hi⟩ := uq5 t i
  obtain ⟨j',hj⟩ := uq5 t j
  rw [ha,hb,hc,hd,hf,hg,hh,hi,hj] at z ⊢
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := ind a' b' c' d' f' g' h' i' j' (by
   apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)))
   linear_combination z)
  simp
 have eq (v : F[X]) (z : ∀ t,residue 256 t v=0) : v=0 := by
  ext n
  simpa using congrArg (fun p : F[X] => p.coeff n) (z (n%256))
 exact ⟨eq a (fun t=>(pass t).1),eq b (fun t=>(pass t).2.1),eq c (fun t=>(pass t).2.2.1),
   eq d (fun t=>(pass t).2.2.2.1),eq f (fun t=>(pass t).2.2.2.2.1),
   eq g (fun t=>(pass t).2.2.2.2.2.1),eq h (fun t=>(pass t).2.2.2.2.2.2.1),
   eq i (fun t=>(pass t).2.2.2.2.2.2.2.1),eq j (fun t=>(pass t).2.2.2.2.2.2.2.2)⟩

private theorem ident {e : F[X]} (w : Fin 3 → Fin 3 → F[X]) (hh : AddPoly h) (ll : AddPoly l) :
 taylorAlgHom X (loc w e p h l) =
 expand e (e*h+p) l
  (w 0 0+w 1 0*h+w 2 0*h^2+w 0 1*l+w 1 1*h*l+w 2 1*h^2*l+w 0 2*l^2+w 1 2*h*l^2+w 2 2*h^2*l^2)
  (w 1 0+w 1 1*l+w 1 2*l^2) (w 2 0+w 2 1*l+w 2 2*l^2)
  (w 0 1+w 1 1*h+w 2 1*h^2) (w 1 1) (w 2 1)
  (w 0 2+w 1 2*h+w 2 2*h^2) (w 1 2) (w 2 2) := by
 have ct (v : F[X]) : taylorAlgHom X (C v) = C v := taylor_C _ _
 simp only [loc,map_sum,map_mul,map_add,map_pow,ct,undo,spread _ hh,spread _ ll,
   Fin.sum_univ_three,Fin.val_zero,Fin.val_one,Fin.val_two, Nat.sub_zero,
   show (2:ℕ)-1=1 by decide,Nat.sub_self,pow_zero,pow_one,mul_one]
 simp only [expand,here,map_add,map_mul,map_pow,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
   add_pow_char _ _ 2]
 ring_nf
 simp only [CharTwo.two_eq_zero,mul_zero,add_zero,zero_add]


private theorem clearGrid [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
 (rt : Joint S R) (big : 1044 < R.card) (de : S.e.natDegree ≤ 58) (dp : p.natDegree ≤ 58)
 (ind : Independent S.e (S.e*h+p) l)
 (w : Fin 3 → Fin 3 → F[X]) (dw : ∀ i j,(w i j).natDegree≤928)
 (van : (∑ i,∑ j,w i j * h^i.val * S.U^j.val * (S.e^256)^(2-j.val)) = 0) :
 ∀ i j,w i j = 0 := by
 have dv := allShift (loc w S.e p h l) ((loc_deg dw de dp).trans_lt big)
  (fun x hx => loc_zero f van x (rt _ hx))
 rw [ident w f.high f.low] at dv
 obtain ⟨a,b,c,d,u,v,g,i,j⟩ := kill ind _ _ _ _ _ _ _ _ _ dv
 simp only [u,v,i,j,zero_mul,add_zero] at b c d g
 simp only [u,v,i,j,b,c,d,g,zero_mul,add_zero] at a
 intro s t
 fin_cases s <;> fin_cases t <;> first | exact a | exact b | exact c | exact d | exact u | exact v | exact g | exact i | exact j

theorem uBCD [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
 (rt : Joint S R) (dh : h.natDegree = 8192) (lo : 8192 ≤ S.U.natDegree) (hi : S.U.natDegree ≤ 14975)
 (ind : Independent S.e (S.e*h+p) l) :
 8 * R.card ≤ 17312 + 2 * S.U.natDegree := by
 by_cases small : R.card ≤ 1044
 · omega
 have top := f.top
 have de : S.e.natDegree ≤ 58 := by omega
 have dp : p.natDegree ≤ 58 := by omega
 have ax := f.u4e dh (by decide) 58 (by omega)
 obtain ⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z : Fin 3 × Fin 3 × Fin 929) : F[X] :=
   h ^ z.1.val * S.U ^ z.2.1.val * (S.e^256)^(2-z.2.1.val) * X^z.2.2.val
 have pk (z) : Packed S 2 (2*S.ℓ) (2*58+928) (B z) := by
  have p1 : Packed S 2 0 (2*58) (h^z.1.val) := by
   have q := (ax.1.pow (2-z.1.val)).mul (ax.2.pow z.1.val)
   have hz : z.1.val ≤ 2 := by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    ← add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have p2 : Packed S 0 (2*S.ℓ) 0 (S.U ^ z.2.1.val * (S.e^256)^(2-z.2.1.val)) := by
   have q := (pu.pow z.2.1.val).mul (pv.pow (2-z.2.1.val))
   rw [mul_zero,mul_zero,zero_add,←add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega,
     f.len] at q
   rw [f.len]
   exact q
  simpa only [B,add_zero,zero_add,←mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
    (c' := 2*58+928) (by omega)
 have deg (z) : (B z).natDegree ≤ 16384+2*S.U.natDegree+928 := by
  have d1 : (h^z.1.val).natDegree ≤ 16384 := by rw [natDegree_pow,dh]; omega
  have d2 : (S.U^z.2.1.val * (S.e^256)^(2-z.2.1.val)).natDegree ≤ 2*S.U.natDegree := by
   apply natDegree_mul_le.trans
   rw [natDegree_pow,natDegree_pow,natDegree_pow]
   apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree ≤ S.U.natDegree by omega)) _).trans
   rw [←add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega]
  unfold B
  rw [mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow];omega))
 have good (w : Fin 3 × Fin 3 × Fin 929 → F) (nz : w≠0) :
  (∑ z,C (w z)*B z)≠0 := by
  intro hz
  let r (i j : Fin 3) : F[X] := row (fun t : Fin 929 => w (i,j,t))
  have van : (∑ i,∑ j,r i j * h^i.val * S.U^j.val * (S.e^256)^(2-j.val)) = 0 := by
   rw [←hz, Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro i _
   rw [Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold r row
   rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  have zr := clearGrid f rt (by omega) de dp ind r (fun _ _ => row_deg _) van
  apply nz
  funext ⟨i,j,t⟩
  exact row_zero (fun t : Fin 929 => w (i,j,t)) (zr i j) t
 have cnt : (2*58+928+1)*8 < Fintype.card (Fin 3 × Fin 3 × Fin 929) := by
   simp only [Fintype.card_prod,Fintype.card_fin]
   decide
 obtain ⟨Q,qn,qd,cut⟩ := interpolateWith S B 2 (2*S.ℓ) (2*58+928) 8 _ pk deg good
    (by rw [f.len]; decide) cnt
 have bound : Cut S ((16384+2*S.U.natDegree+928)/8) := ⟨8,by decide,Q,qn,by omega,cut⟩
 have cc := cut_card bound rt
 omega

theorem price [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
 (rt : Joint S R) (dh : h.natDegree = 8192) (lo : 8192 ≤ S.U.natDegree) (hi : S.U.natDegree ≤ 14080)
 (ind : Independent S.e (S.e*h+p) l) :
 3 * R.card ≤ 4550 + S.U.natDegree := by
 have step:=uBCD f rt dh lo (by omega) ind
 omega





private def loc31 (w : Fin 4 → Fin 2 → F[X]) (e p h l : F[X]) : F[X][X] :=
 ∑ i, ∑ j, step (w i j) * (C e*here h + C p)^i.val * C e^(3-i.val) * here l^j.val

private theorem uCTQ {w : Fin 4 → Fin 2 → F[X]} {e : F[X]} {k d : ℕ}
 (dw : ∀ i j,(w i j).natDegree ≤ k) (de : e.natDegree ≤ d) (dp : p.natDegree ≤ d) :
 (Bivariate.swap (loc31 w e p h l)).natDegree ≤ k+3*d := by
 simp only [loc31,map_sum,map_mul,map_add,map_pow,swapStep,swapHere,Bivariate.swap_C]
 apply natDegree_sum_le_of_forall_le
 intro i _
 apply natDegree_sum_le_of_forall_le
 intro j _
 have m : (here e * C h + here p).natDegree ≤ d :=
  (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans
   (by rw [natDegree_C,add_zero]; exact (here_deg e).trans de)) ((here_deg p).trans dp))
 apply natDegree_mul_le.trans
 rw [natDegree_pow,natDegree_C,mul_zero,add_zero]
 apply natDegree_mul_le.trans
 rw [natDegree_pow]
 apply (Nat.add_le_add natDegree_mul_le (Nat.mul_le_mul_left _ ((here_deg e).trans de))).trans
 rw [natDegree_pow]
 apply (Nat.add_le_add_right (Nat.add_le_add ((step_deg _).trans (dw i j)) (Nat.mul_le_mul_left _ m)) _).trans
 rw [add_assoc,←add_mul,show i.val+(3-i.val)=3 by omega]

private theorem uCAs {A : Type} [CommRing A] (σ : F →+* A) (x y : A)
 (w : Fin 4 → Fin 2 → F[X]) (e p h l : F[X]) :
 see σ y x (loc31 w e p h l) =
 ∑ i,∑ j,(w i j).eval₂ σ (x+y)*(e.eval₂ σ x*h.eval₂ σ y + p.eval₂ σ x)^i.val *
  (e.eval₂ σ x)^(3-i.val) * (l.eval₂ σ y)^j.val := by
 simp only [loc31,map_sum,map_mul,map_add,map_pow,see_here,see_step,see_eval,add_comm]

private theorem uCTR {w : Fin 4 → Fin 2 → F[X]} (f : Frame S 256 8192 h l p)
 (rel : (∑ i,∑ j,w i j * h^i.val * S.U^j.val * (S.e^256)^(1-j.val)) = 0)
 (x : F) (hx : S.J.eval x=0 ∧ S.U.eval x=0 ∧ S.e.eval x ≠0) :
 X^256 ∣ (loc31 w S.e p h l).map (evalRingHom x) := by
 let I:=Ideal.span ({(X:F[X])^256}:Set F[X])
 let A:=F[X] ⧸ I
 let q : F[X] →+* A:=Ideal.Quotient.mk I
 rw [← Ideal.mem_span_singleton,←Ideal.Quotient.eq_zero_iff_mem]
 change q _ = 0
 rcases subsingleton_or_nontrivial A with hs|ht
 ·exact Subsingleton.elim _ _
 letI : Nontrivial A:=ht
 let σ : F →+* A:=q.comp C
 let y := q X
 let a := σ x
 haveI : CharP A 2:=charP_of_injective_ringHom σ.injective 2
 have nil : y^(2^8)=0 := by
  unfold y
  rw [←map_pow]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have ev (t : F[X]) : t.eval₂ σ a = σ (t.eval x) := eval₂_at_apply _ _
 have hu : IsUnit (S.e.eval₂ σ a) := by rw [ev];exact (isUnit_iff_ne_zero.mpr hx.2.2).map σ
 have hj : S.e.eval₂ σ a*h.eval₂ σ a = p.eval₂ σ a := by
  have z : S.J.eval₂ σ a = 0 := by rw [ev,hx.1,map_zero]
  rw [f.ej,eval₂_add,eval₂_mul,mul_comm] at z
  simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
 have hh : S.e.eval₂ σ a*h.eval₂ σ y+p.eval₂ σ a = S.e.eval₂ σ a*h.eval₂ σ (a+y) := by
  rw [f.high A σ a y,←hj,mul_add,add_comm]
 have u : S.U.eval₂ σ (a+y) = l.eval₂ σ y * (S.e.eval₂ σ a)^256 := by
  have z : S.U.eval₂ σ a = 0 := by rw [ev,hx.2.1,map_zero]
  rw [f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow] at z
  rw [f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.low A σ a y,
    show (256:ℕ)=2^8 by decide,step_pow σ a y 8 nil, step_pow σ a y 8 nil]
  linear_combination z
 have evQ : (q.comp (mapRingHom (evalRingHom x))) =
  (see σ y a) := by
  ext <;> simp [see,σ,a,y]
 change (q.comp (mapRingHom (evalRingHom x))) (loc31 w S.e p h l) = 0
 rw [evQ]
 rw [uCAs,hh]
 apply (hu.pow 256).mul_right_inj.mp
 rw [mul_zero]
 have vv := congrArg (eval₂RingHom σ (a+y)) rel
 simp only [map_zero,map_sum,map_mul,map_pow,coe_eval₂RingHom,u,
   show (256:ℕ)=2^8 by decide,step_pow σ a y 8 nil] at vv
 rw [← mul_zero ((S.e.eval₂ σ a)^3),←vv]
 simp only [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 rw [mul_pow,mul_pow]
 have ri := show i.val+(3-i.val)=3 by omega
 have rj := show j.val+(1-j.val)=1 by omega
 generalize (S.e.eval₂ σ a) = v
 have i2 : v^i.val * v^(3-i.val)=v^3 := by rw [←pow_add,ri]
 have j2 : (v^(2^8))^j.val * (v^(2^8))^(1-j.val)=v^256 := by rw [←pow_add,rj,←pow_mul];rfl
 linear_combination (w i j).eval₂ σ (a+y)*(h.eval₂ σ (a+y))^i.val*(l.eval₂ σ y)^j.val *
   (v^256*i2-v^3*j2)


def u56 (e r L : F[X]) : Prop :=
 ∀ a b c d f g h i : F[X],
  a^256*e^3 + b^256*r*e^2 + c^256*r^2*e + d^256*r^3 +
    f^256*L*e^3 + g^256*L*r*e^2 + h^256*L*r^2*e + i^256*L*r^3 = 0 →
  a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ f=0 ∧ g=0 ∧ h=0 ∧ i=0

private def uATM (e r L a b c d f g h i : F[X]) : F[X][X] :=
 C (e^3)*here a + C (r*e^2)*here b + C (r^2*e)*here c + C (r^3)*here d +
 C (L*e^3)*here f + C (L*r*e^2)*here g + C (L*r^2*e)*here h + C (L*r^3)*here i

private theorem kill31 [PerfectRing F 2] {e r L : F[X]} (ind : u56 e r L)
 (a b c d f g h i : F[X])
 (van : (X+C X)^256 ∣ uATM e r L a b c d f g h i) :
 a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ f=0 ∧ g=0 ∧ h=0 ∧ i=0 := by
 have pass (t : ℕ) :
   residue 256 t a = 0 ∧ residue 256 t b = 0 ∧ residue 256 t c = 0 ∧
   residue 256 t d = 0 ∧ residue 256 t f = 0 ∧ residue 256 t g = 0 ∧
   residue 256 t h = 0 ∧ residue 256 t i = 0 := by
  have z := uBCS t van
  simp only [uATM,uAkl,eval_add,uBCR] at z
  obtain ⟨a',ha⟩ := uq5 t a
  obtain ⟨b',hb⟩ := uq5 t b
  obtain ⟨c',hc⟩ := uq5 t c
  obtain ⟨d',hd⟩ := uq5 t d
  obtain ⟨f',hf⟩ := uq5 t f
  obtain ⟨g',hg⟩ := uq5 t g
  obtain ⟨h',hh⟩ := uq5 t h
  obtain ⟨i',hi⟩ := uq5 t i
  rw [ha,hb,hc,hd,hf,hg,hh,hi] at z ⊢
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := ind a' b' c' d' f' g' h' i' (by
   apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)))
   linear_combination z)
  simp
 have eq (v : F[X]) (z : ∀ t,residue 256 t v=0) : v=0 := by
  ext n
  simpa using congrArg (fun p : F[X] => p.coeff n) (z (n%256))
 exact ⟨eq a (fun t=>(pass t).1),eq b (fun t=>(pass t).2.1),eq c (fun t=>(pass t).2.2.1),
   eq d (fun t=>(pass t).2.2.2.1),eq f (fun t=>(pass t).2.2.2.2.1),
   eq g (fun t=>(pass t).2.2.2.2.2.1),eq h (fun t=>(pass t).2.2.2.2.2.2.1),
   eq i (fun t=>(pass t).2.2.2.2.2.2.2)⟩

private theorem uCN6 {e : F[X]} (w : Fin 4 → Fin 2 → F[X]) (hh : AddPoly h) (ll : AddPoly l) :
 taylorAlgHom X (loc31 w e p h l) =
 uATM e (e*h+p) l
  (w 0 0+w 1 0*h+w 2 0*h^2+w 3 0*h^3+w 0 1*l+w 1 1*h*l+w 2 1*h^2*l+w 3 1*h^3*l)
  (w 1 0+w 3 0*h^2+w 1 1*l+w 3 1*h^2*l)
  (w 2 0+w 3 0*h+w 2 1*l+w 3 1*h*l)
  (w 3 0+w 3 1*l)
  (w 0 1+w 1 1*h+w 2 1*h^2+w 3 1*h^3)
  (w 1 1+w 3 1*h^2) (w 2 1+w 3 1*h) (w 3 1) := by
 have ct (v : F[X]) : taylorAlgHom X (C v) = C v := taylor_C _ _
 simp only [loc31,map_mul,map_add,map_pow,ct,undo,spread _ hh,spread _ ll,
   Fin.sum_univ_four,Fin.sum_univ_two,Fin.val_zero,Fin.val_one,Fin.val_two,
   show (3 : Fin 4).val = 3 by rfl, Nat.sub_zero,
   show (3:ℕ)-1=2 by decide,show (3:ℕ)-2=1 by decide, Nat.sub_self,pow_zero,pow_one,mul_one]
 have cube (x y : F[X][X]) : (x+y)^3=x^3+x^2*y+x*y^2+y^3 := by
  rw [pow_succ, add_pow_char _ _ 2]; ring
 simp only [uATM,here,map_add,map_mul,map_pow,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_pow, cube, add_pow_char _ _ 2]
 ring_nf
 simp only [show (3 : F[X][X])=1 by linear_combination (CharTwo.two_eq_zero (R:=F[X][X])), CharTwo.two_eq_zero,mul_zero,add_zero,zero_add,mul_one]


private theorem uBdg [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
 (rt : Joint S R) (big : 1320 < R.card) (de : S.e.natDegree ≤ 55) (dp : p.natDegree ≤ 55)
 (ind : u56 S.e (S.e*h+p) l)
 (w : Fin 4 → Fin 2 → F[X]) (dw : ∀ i j,(w i j).natDegree≤1155)
 (van : (∑ i,∑ j,w i j * h^i.val * S.U^j.val * (S.e^256)^(1-j.val)) = 0) :
 ∀ i j,w i j = 0 := by
 have dv := allShift (loc31 w S.e p h l) ((uCTQ dw de dp).trans_lt big)
  (fun x hx => uCTR f van x (rt _ hx))
 rw [uCN6 w f.high f.low] at dv
 obtain ⟨a,b,c,d,u,v,g,i⟩ := kill31 ind _ _ _ _ _ _ _ _ dv
 simp only [i,zero_mul,add_zero] at d v g
 simp only [i,d,v,g,zero_mul,add_zero] at b c u
 simp only [i,d,v,g,b,c,u,zero_mul,add_zero] at a
 intro s t
 fin_cases s <;> fin_cases t <;> first | exact a | exact b | exact c | exact d | exact u | exact v | exact g | exact i

theorem uBCA [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
 (rt : Joint S R) (dh : h.natDegree = 8192) (lo : 12288 ≤ S.U.natDegree) (hi : S.U.natDegree ≤ 14080)
 (ind : u56 S.e (S.e*h+p) l) :
 3 * R.card ≤ 4550 + S.U.natDegree := by
 by_cases small : R.card ≤ 1320
 · omega
 have top := f.top
 have de : S.e.natDegree ≤ 55 := by omega
 have dp : p.natDegree ≤ 55 := by omega
 have ax := f.u4e dh (by decide) 55 (by omega)
 obtain ⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z : Fin 4 × Fin 2 × Fin 1156) : F[X] :=
   h ^ z.1.val * S.U ^ z.2.1.val * (S.e^256)^(1-z.2.1.val) * X^z.2.2.val
 have pk (z) : Packed S 3 (1*S.ℓ) (3*55+1155) (B z) := by
  have p1 : Packed S 3 0 (3*55) (h^z.1.val) := by
   have q := (ax.1.pow (3-z.1.val)).mul (ax.2.pow z.1.val)
   have hz : z.1.val ≤ 3 := by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    ← add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have p2 : Packed S 0 (1*S.ℓ) 0 (S.U ^ z.2.1.val * (S.e^256)^(1-z.2.1.val)) := by
   have q := (pu.pow z.2.1.val).mul (pv.pow (1-z.2.1.val))
   rw [mul_zero,mul_zero,zero_add,←add_mul,show z.2.1.val+(1-z.2.1.val)=1 by omega,
     f.len] at q
   rw [f.len]
   exact q
  simpa only [B,add_zero,zero_add,←mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
    (c' := 3*55+1155) (by omega)
 have deg (z) : (B z).natDegree ≤ 24576+1*S.U.natDegree+1155 := by
  have d1 : (h^z.1.val).natDegree ≤ 24576 := by rw [natDegree_pow,dh]; omega
  have d2 : (S.U^z.2.1.val * (S.e^256)^(1-z.2.1.val)).natDegree ≤ 1*S.U.natDegree := by
   apply natDegree_mul_le.trans
   rw [natDegree_pow,natDegree_pow,natDegree_pow]
   apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree ≤ S.U.natDegree by omega)) _).trans
   rw [←add_mul,show z.2.1.val+(1-z.2.1.val)=1 by omega]
  unfold B
  rw [mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow];omega))
 have good (w : Fin 4 × Fin 2 × Fin 1156 → F) (nz : w≠0) :
  (∑ z,C (w z)*B z)≠0 := by
  intro hz
  let r (i : Fin 4) (j : Fin 2) : F[X] := row (fun t : Fin 1156 => w (i,j,t))
  have van : (∑ i,∑ j,r i j * h^i.val * S.U^j.val * (S.e^256)^(1-j.val)) = 0 := by
   rw [←hz, Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro i _
   rw [Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold r row
   rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  have zr := uBdg f rt (by omega) de dp ind r (fun _ _ => row_deg _) van
  apply nz
  funext ⟨i,j,t⟩
  exact row_zero (fun t : Fin 1156 => w (i,j,t)) (zr i j) t
 have cnt : (3*55+1155+1)*7 < Fintype.card (Fin 4 × Fin 2 × Fin 1156) := by
   simp only [Fintype.card_prod,Fintype.card_fin]
   decide
 obtain ⟨Q,qn,qd,cut⟩ := interpolateWith S B 3 (1*S.ℓ) (3*55+1155) 7 _ pk deg good
    (by rw [f.len]; decide) cnt
 have bound : Cut S ((24576+1*S.U.natDegree+1155)/7) := ⟨7,by decide,Q,qn,by omega,cut⟩
 have cc := cut_card bound rt
 omega

theorem uBCD75 [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
 (rt : Joint S R) (dh : h.natDegree = 8192) (lo : 8192 ≤ S.U.natDegree) (hi : S.U.natDegree ≤ 14976)
 (ind : Independent S.e (S.e*h+p) l) :
 8 * R.card ≤ 17312 + 2 * S.U.natDegree := by
 by_cases small : R.card ≤ 1044
 · omega
 have top := f.top
 have de : S.e.natDegree ≤ 58 := by omega
 have dp : p.natDegree ≤ 58 := by omega
 have ax := f.u4e dh (by decide) 58 (by omega)
 obtain ⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z : Fin 3 × Fin 3 × Fin 929) : F[X] :=
   h ^ z.1.val * S.U ^ z.2.1.val * (S.e^256)^(2-z.2.1.val) * X^z.2.2.val
 have pk (z) : Packed S 2 (2*S.ℓ) (2*58+928) (B z) := by
  have p1 : Packed S 2 0 (2*58) (h^z.1.val) := by
   have q := (ax.1.pow (2-z.1.val)).mul (ax.2.pow z.1.val)
   have hz : z.1.val ≤ 2 := by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    ← add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have p2 : Packed S 0 (2*S.ℓ) 0 (S.U ^ z.2.1.val * (S.e^256)^(2-z.2.1.val)) := by
   have q := (pu.pow z.2.1.val).mul (pv.pow (2-z.2.1.val))
   rw [mul_zero,mul_zero,zero_add,←add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega,
     f.len] at q
   rw [f.len]
   exact q
  simpa only [B,add_zero,zero_add,←mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
    (c' := 2*58+928) (by omega)
 have deg (z) : (B z).natDegree ≤ 16384+2*S.U.natDegree+928 := by
  have d1 : (h^z.1.val).natDegree ≤ 16384 := by rw [natDegree_pow,dh]; omega
  have d2 : (S.U^z.2.1.val * (S.e^256)^(2-z.2.1.val)).natDegree ≤ 2*S.U.natDegree := by
   apply natDegree_mul_le.trans
   rw [natDegree_pow,natDegree_pow,natDegree_pow]
   apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree ≤ S.U.natDegree by omega)) _).trans
   rw [←add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega]
  unfold B
  rw [mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow];omega))
 have good (w : Fin 3 × Fin 3 × Fin 929 → F) (nz : w≠0) :
  (∑ z,C (w z)*B z)≠0 := by
  intro hz
  let r (i j : Fin 3) : F[X] := row (fun t : Fin 929 => w (i,j,t))
  have van : (∑ i,∑ j,r i j * h^i.val * S.U^j.val * (S.e^256)^(2-j.val)) = 0 := by
   rw [←hz, Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro i _
   rw [Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold r row
   rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  have zr := clearGrid f rt (by omega) de dp ind r (fun _ _ => row_deg _) van
  apply nz
  funext ⟨i,j,t⟩
  exact row_zero (fun t : Fin 929 => w (i,j,t)) (zr i j) t
 have cnt : (2*58+928+1)*8 < Fintype.card (Fin 3 × Fin 3 × Fin 929) := by
   simp only [Fintype.card_prod,Fintype.card_fin]
   decide
 obtain ⟨Q,qn,qd,cut⟩ := interpolateWith S B 2 (2*S.ℓ) (2*58+928) 8 _ pk deg good
    (by rw [f.len]; decide) cnt
 have bound : Cut S ((16384+2*S.U.natDegree+928)/8) := ⟨8,by decide,Q,qn,by omega,cut⟩
 have cc := cut_card bound rt
 omega



theorem uBCD75_lo [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
 (rt : Joint S R) (dh : h.natDegree = 8192) (lo : 8192 ≤ S.U.natDegree) (hi : S.U.natDegree ≤ 9856)
 (ind : Independent S.e (S.e*h+p) l) :
 4 * R.card ≤ 8496 + S.U.natDegree := by
 by_cases small : R.card ≤ 1044
 · omega
 have top := f.top
 have de : S.e.natDegree ≤ 38 := by omega
 have dp : p.natDegree ≤ 38 := by omega
 have ax := f.u4e dh (by decide) 38 (by omega)
 obtain ⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z : Fin 3 × Fin 3 × Fin 609) : F[X] :=
   h ^ z.1.val * S.U ^ z.2.1.val * (S.e^256)^(2-z.2.1.val) * X^z.2.2.val
 have pk (z) : Packed S 2 (2*S.ℓ) (2*38+608) (B z) := by
  have p1 : Packed S 2 0 (2*38) (h^z.1.val) := by
   have q := (ax.1.pow (2-z.1.val)).mul (ax.2.pow z.1.val)
   have hz : z.1.val ≤ 2 := by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    ← add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have p2 : Packed S 0 (2*S.ℓ) 0 (S.U ^ z.2.1.val * (S.e^256)^(2-z.2.1.val)) := by
   have q := (pu.pow z.2.1.val).mul (pv.pow (2-z.2.1.val))
   rw [mul_zero,mul_zero,zero_add,←add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega,
     f.len] at q
   rw [f.len]
   exact q
  simpa only [B,add_zero,zero_add,←mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
    (c' := 2*38+608) (by omega)
 have deg (z) : (B z).natDegree ≤ 16384+2*S.U.natDegree+608 := by
  have d1 : (h^z.1.val).natDegree ≤ 16384 := by rw [natDegree_pow,dh]; omega
  have d2 : (S.U^z.2.1.val * (S.e^256)^(2-z.2.1.val)).natDegree ≤ 2*S.U.natDegree := by
   apply natDegree_mul_le.trans
   rw [natDegree_pow,natDegree_pow,natDegree_pow]
   apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree ≤ S.U.natDegree by omega)) _).trans
   rw [←add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega]
  unfold B
  rw [mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow];omega))
 have good (w : Fin 3 × Fin 3 × Fin 609 → F) (nz : w≠0) :
  (∑ z,C (w z)*B z)≠0 := by
  intro hz
  let r (i j : Fin 3) : F[X] := row (fun t : Fin 609 => w (i,j,t))
  have van : (∑ i,∑ j,r i j * h^i.val * S.U^j.val * (S.e^256)^(2-j.val)) = 0 := by
   rw [←hz, Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro i _
   rw [Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold r row
   rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  have zr := clearGrid f rt (by omega) (by omega) (by omega) ind r (fun _ _ => (row_deg _).trans (by decide)) van
  apply nz
  funext ⟨i,j,t⟩
  exact row_zero (fun t : Fin 609 => w (i,j,t)) (zr i j) t
 have cnt : (2*38+608+1)*8 < Fintype.card (Fin 3 × Fin 3 × Fin 609) := by
   simp only [Fintype.card_prod,Fintype.card_fin]
   decide
 obtain ⟨Q,qn,qd,cut⟩ := interpolateWith S B 2 (2*S.ℓ) (2*38+608) 8 _ pk deg good
    (by rw [f.len]; decide) cnt
 have bound : Cut S ((16384+2*S.U.natDegree+608)/8) := ⟨8,by decide,Q,qn,by omega,cut⟩
 have cc := cut_card bound rt
 omega



theorem uBCA75 [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
 (rt : Joint S R) (dh : h.natDegree = 8192) (lo : 12288 ≤ S.U.natDegree) (hi : S.U.natDegree ≤ 14080)
 (ind : u56 S.e (S.e*h+p) l) :
 7 * R.card ≤ 25731 + S.U.natDegree := by
 by_cases small : R.card ≤ 1320
 · omega
 have top := f.top
 have de : S.e.natDegree ≤ 55 := by omega
 have dp : p.natDegree ≤ 55 := by omega
 have ax := f.u4e dh (by decide) 55 (by omega)
 obtain ⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z : Fin 4 × Fin 2 × Fin 1156) : F[X] :=
   h ^ z.1.val * S.U ^ z.2.1.val * (S.e^256)^(1-z.2.1.val) * X^z.2.2.val
 have pk (z) : Packed S 3 (1*S.ℓ) (3*55+1155) (B z) := by
  have p1 : Packed S 3 0 (3*55) (h^z.1.val) := by
   have q := (ax.1.pow (3-z.1.val)).mul (ax.2.pow z.1.val)
   have hz : z.1.val ≤ 3 := by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    ← add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have p2 : Packed S 0 (1*S.ℓ) 0 (S.U ^ z.2.1.val * (S.e^256)^(1-z.2.1.val)) := by
   have q := (pu.pow z.2.1.val).mul (pv.pow (1-z.2.1.val))
   rw [mul_zero,mul_zero,zero_add,←add_mul,show z.2.1.val+(1-z.2.1.val)=1 by omega,
     f.len] at q
   rw [f.len]
   exact q
  simpa only [B,add_zero,zero_add,←mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
    (c' := 3*55+1155) (by omega)
 have deg (z) : (B z).natDegree ≤ 24576+1*S.U.natDegree+1155 := by
  have d1 : (h^z.1.val).natDegree ≤ 24576 := by rw [natDegree_pow,dh]; omega
  have d2 : (S.U^z.2.1.val * (S.e^256)^(1-z.2.1.val)).natDegree ≤ 1*S.U.natDegree := by
   apply natDegree_mul_le.trans
   rw [natDegree_pow,natDegree_pow,natDegree_pow]
   apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree ≤ S.U.natDegree by omega)) _).trans
   rw [←add_mul,show z.2.1.val+(1-z.2.1.val)=1 by omega]
  unfold B
  rw [mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow];omega))
 have good (w : Fin 4 × Fin 2 × Fin 1156 → F) (nz : w≠0) :
  (∑ z,C (w z)*B z)≠0 := by
  intro hz
  let r (i : Fin 4) (j : Fin 2) : F[X] := row (fun t : Fin 1156 => w (i,j,t))
  have van : (∑ i,∑ j,r i j * h^i.val * S.U^j.val * (S.e^256)^(1-j.val)) = 0 := by
   rw [←hz, Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro i _
   rw [Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold r row
   rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  have zr := uBdg f rt (by omega) de dp ind r (fun _ _ => row_deg _) van
  apply nz
  funext ⟨i,j,t⟩
  exact row_zero (fun t : Fin 1156 => w (i,j,t)) (zr i j) t
 have cnt : (3*55+1155+1)*7 < Fintype.card (Fin 4 × Fin 2 × Fin 1156) := by
   simp only [Fintype.card_prod,Fintype.card_fin]
   decide
 obtain ⟨Q,qn,qd,cut⟩ := interpolateWith S B 3 (1*S.ℓ) (3*55+1155) 7 _ pk deg good
    (by rw [f.len]; decide) cnt
 have bound : Cut S ((24576+1*S.U.natDegree+1155)/7) := ⟨7,by decide,Q,qn,by omega,cut⟩
 have cc := cut_card bound rt
 omega

private theorem clearGrid_dyn [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
 (rt : Joint S R) (c : ℕ) (big : 18*c < R.card) (de : S.e.natDegree ≤ c) (dp : p.natDegree ≤ c)
 (ind : Independent S.e (S.e*h+p) l)
 (w : Fin 3 → Fin 3 → F[X]) (dw : ∀ i j,(w i j).natDegree ≤ 16*c)
 (van : (∑ i,∑ j,w i j * h^i.val * S.U^j.val * (S.e^256)^(2-j.val)) = 0) :
 ∀ i j,w i j = 0 := by
 have dv := allShift (loc w S.e p h l) ((loc_deg dw de dp).trans_lt (by omega))
  (fun x hx => loc_zero f van x (rt _ hx))
 rw [ident w f.high f.low] at dv
 obtain ⟨a,b,c0,d,u,v,g,i,j⟩ := kill ind _ _ _ _ _ _ _ _ _ dv
 simp only [u,v,i,j,zero_mul,add_zero] at b c0 d g
 simp only [u,v,i,j,b,c0,d,g,zero_mul,add_zero] at a
 intro s t
 fin_cases s <;> fin_cases t <;> first | exact a | exact b | exact c0 | exact d | exact u | exact v | exact g | exact i | exact j

theorem uBCD75_dyn [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
 (rt : Joint S R) (dh : h.natDegree = 8192)
 (ind : Independent S.e (S.e*h+p) l) :
 128 * R.card ≤ 262144 + 33 * S.U.natDegree := by
 let c := S.U.natDegree / 256
 by_cases small : R.card ≤ 18*c
 · unfold c at small; omega
 have top := f.top
 have de : S.e.natDegree ≤ c := by unfold c; omega
 have dp : p.natDegree ≤ c := by unfold c; omega
 have ax := f.u4e dh (by decide) c (by omega)
 obtain ⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z : Fin 3 × Fin 3 × Fin (16*c+1)) : F[X] :=
   h ^ z.1.val * S.U ^ z.2.1.val * (S.e^256)^(2-z.2.1.val) * X^z.2.2.val
 have pk (z) : Packed S 2 (2*S.ℓ) (2*c+16*c) (B z) := by
  have p1 : Packed S 2 0 (2*c) (h^z.1.val) := by
   have q := (ax.1.pow (2-z.1.val)).mul (ax.2.pow z.1.val)
   have hz : z.1.val ≤ 2 := by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    ← add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have p2 : Packed S 0 (2*S.ℓ) 0 (S.U ^ z.2.1.val * (S.e^256)^(2-z.2.1.val)) := by
   have q := (pu.pow z.2.1.val).mul (pv.pow (2-z.2.1.val))
   rw [mul_zero,mul_zero,zero_add,←add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega,
     f.len] at q
   rw [f.len]
   exact q
  simpa only [B,add_zero,zero_add,←mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
    (c' := 2*c+16*c) (by omega)
 have deg (z) : (B z).natDegree ≤ 16384+2*S.U.natDegree+16*c := by
  have d1 : (h^z.1.val).natDegree ≤ 16384 := by rw [natDegree_pow,dh]; omega
  have d2 : (S.U^z.2.1.val * (S.e^256)^(2-z.2.1.val)).natDegree ≤ 2*S.U.natDegree := by
   apply natDegree_mul_le.trans
   rw [natDegree_pow,natDegree_pow,natDegree_pow]
   apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree ≤ S.U.natDegree by omega)) _).trans
   rw [←add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega]
  unfold B
  rw [mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow];omega))
 have good (w : Fin 3 × Fin 3 × Fin (16*c+1) → F) (nz : w≠0) :
  (∑ z,C (w z)*B z)≠0 := by
  intro hz
  let r (i j : Fin 3) : F[X] := row (fun t : Fin (16*c+1) => w (i,j,t))
  have van : (∑ i,∑ j,r i j * h^i.val * S.U^j.val * (S.e^256)^(2-j.val)) = 0 := by
   rw [←hz, Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro i _
   rw [Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold r row
   rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  have zr := clearGrid_dyn f rt c (by omega) de dp ind r (fun _ _ => row_deg _) van
  apply nz
  funext ⟨i,j,t⟩
  exact row_zero (fun t : Fin (16*c+1) => w (i,j,t)) (zr i j) t
 have cnt : (2*c+16*c+1)*8 < Fintype.card (Fin 3 × Fin 3 × Fin (16*c+1)) := by
   simp only [Fintype.card_prod,Fintype.card_fin]
   omega
 obtain ⟨Q,qn,qd,cut⟩ := interpolateWith S B 2 (2*S.ℓ) (2*c+16*c) 8 _ pk deg good
    (by rw [f.len]; decide) cnt
 have bound : Cut S ((16384+2*S.U.natDegree+16*c)/8) := ⟨8,by decide,Q,qn,by omega,cut⟩
 have cc := cut_card bound rt
 unfold c at cc; omega


private theorem uBdg_dyn [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
 (rt : Joint S R) (c : ℕ) (big : 24*c < R.card) (de : S.e.natDegree ≤ c) (dp : p.natDegree ≤ c)
 (ind : u56 S.e (S.e*h+p) l)
 (w : Fin 4 → Fin 2 → F[X]) (dw : ∀ i j,(w i j).natDegree ≤ 21*c)
 (van : (∑ i,∑ j,w i j * h^i.val * S.U^j.val * (S.e^256)^(1-j.val)) = 0) :
 ∀ i j,w i j = 0 := by
 have dv := allShift (loc31 w S.e p h l) ((uCTQ dw de dp).trans_lt (by omega))
  (fun x hx => uCTR f van x (rt _ hx))
 rw [uCN6 w f.high f.low] at dv
 obtain ⟨a,b,c0,d,u,v,g,i⟩ := kill31 ind _ _ _ _ _ _ _ _ dv
 simp only [i,zero_mul,add_zero] at d v g
 simp only [i,d,v,g,zero_mul,add_zero] at b c0 u
 simp only [i,d,v,g,b,c0,u,zero_mul,add_zero] at a
 intro s t
 fin_cases s <;> fin_cases t <;> first | exact a | exact b | exact c0 | exact d | exact u | exact v | exact g | exact i

theorem uBCA75_dyn [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
 (rt : Joint S R) (dh : h.natDegree = 8192)
 (ind : u56 S.e (S.e*h+p) l) :
 1792 * R.card ≤ 6291456 + 277 * S.U.natDegree := by
 let c := S.U.natDegree / 256
 by_cases small : R.card ≤ 24*c
 · unfold c at small; omega
 have top := f.top
 have de : S.e.natDegree ≤ c := by unfold c; omega
 have dp : p.natDegree ≤ c := by unfold c; omega
 have ax := f.u4e dh (by decide) c (by omega)
 obtain ⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z : Fin 4 × Fin 2 × Fin (21*c+1)) : F[X] :=
   h ^ z.1.val * S.U ^ z.2.1.val * (S.e^256)^(1-z.2.1.val) * X^z.2.2.val
 have pk (z) : Packed S 3 (1*S.ℓ) (3*c+21*c) (B z) := by
  have p1 : Packed S 3 0 (3*c) (h^z.1.val) := by
   have q := (ax.1.pow (3-z.1.val)).mul (ax.2.pow z.1.val)
   have hz : z.1.val ≤ 3 := by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    ← add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have p2 : Packed S 0 (1*S.ℓ) 0 (S.U ^ z.2.1.val * (S.e^256)^(1-z.2.1.val)) := by
   have q := (pu.pow z.2.1.val).mul (pv.pow (1-z.2.1.val))
   rw [mul_zero,mul_zero,zero_add,←add_mul,show z.2.1.val+(1-z.2.1.val)=1 by omega,
     f.len] at q
   rw [f.len]
   exact q
  simpa only [B,add_zero,zero_add,←mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
    (c' := 3*c+21*c) (by omega)
 have deg (z) : (B z).natDegree ≤ 24576+1*S.U.natDegree+21*c := by
  have d1 : (h^z.1.val).natDegree ≤ 24576 := by rw [natDegree_pow,dh]; omega
  have d2 : (S.U^z.2.1.val * (S.e^256)^(1-z.2.1.val)).natDegree ≤ 1*S.U.natDegree := by
   apply natDegree_mul_le.trans
   rw [natDegree_pow,natDegree_pow,natDegree_pow]
   apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree ≤ S.U.natDegree by omega)) _).trans
   rw [←add_mul,show z.2.1.val+(1-z.2.1.val)=1 by omega]
  unfold B
  rw [mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow];omega))
 have good (w : Fin 4 × Fin 2 × Fin (21*c+1) → F) (nz : w≠0) :
  (∑ z,C (w z)*B z)≠0 := by
  intro hz
  let r (i : Fin 4) (j : Fin 2) : F[X] := row (fun t : Fin (21*c+1) => w (i,j,t))
  have van : (∑ i,∑ j,r i j * h^i.val * S.U^j.val * (S.e^256)^(1-j.val)) = 0 := by
   rw [←hz, Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro i _
   rw [Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold r row
   rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  have zr := uBdg_dyn f rt c (by omega) de dp ind r (fun _ _ => row_deg _) van
  apply nz
  funext ⟨i,j,t⟩
  exact row_zero (fun t : Fin (21*c+1) => w (i,j,t)) (zr i j) t
 have cnt : (3*c+21*c+1)*7 < Fintype.card (Fin 4 × Fin 2 × Fin (21*c+1)) := by
   simp only [Fintype.card_prod,Fintype.card_fin]
   omega
 obtain ⟨Q,qn,qd,cut⟩ := interpolateWith S B 3 (1*S.ℓ) (3*c+21*c) 7 _ pk deg good
    (by rw [f.len]; decide) cnt
 have bound : Cut S ((24576+1*S.U.natDegree+21*c)/7) := ⟨7,by decide,Q,qn,by omega,cut⟩
 have cc := cut_card bound rt
 unfold c at cc; omega


private theorem uq5_128 [PerfectRing F 2] (i : ℕ) (p : F[X]) :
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

private def project128 (i : ℕ) (p : F[X][X]) : F[X][X] :=
  AddMonoidAlgebra.ofCoeff (p.coeff.filter (fun n => n % 128 = i))

private theorem uAWW_128 (i : ℕ) (p : F[X][X]) (n : ℕ) :
    (project128 i p).coeff n = if n % 128 = i then p.coeff n else 0 := by
  rw [project128, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]

private theorem uAkl_128 (i : ℕ) (p q : F[X][X]) :
    project128 i (p + q) = project128 i p + project128 i q := by
  ext n; simp only [uAWW_128, coeff_add]; split_ifs <;> simp

private theorem uBCQ_128 (i : ℕ) (a : F[X]) (p : F[X][X]) :
    project128 i (C a * p) = C a * project128 i p := by
  ext n; simp only [uAWW_128, coeff_C_mul]; split_ifs <;> simp

private theorem uDAP_128 (i : ℕ) (p : F[X][X]) :
    project128 i (X ^ 128 * p) = X ^ 128 * project128 i p := by
  ext n; simp only [uAWW_128, coeff_X_pow_mul']; split_ifs <;> simp <;> omega

private theorem uBCS_128 (i : ℕ) {p : F[X][X]} (dv : (X + C X) ^ 128 ∣ p) :
    (project128 i p).eval X = 0 := by
  obtain ⟨v, rfl⟩ := dv
  rw [show (128 : ℕ) = 2 ^ 7 by decide, add_pow_char_pow _ _ 2, show (2 : ℕ) ^ 7 = 128 by decide,
    add_mul, ← map_pow, uAkl_128, uDAP_128, uBCQ_128]
  simp [CharTwo.add_self_eq_zero]

private theorem uBCR_128 (i : ℕ) (p a : F[X]) :
    (project128 i (C a * here p)).eval X = a * residue 128 i p := by
  have eq : project128 i (here p) = here (residue 128 i p) := by
    ext n; simp only [uAWW_128, here, coeff_map, coeff_residue]; split_ifs <;> simp
  rw [uBCQ_128, eq, eval_mul, eval_C, here, eval_map, eval₂_C_X]

private theorem allShift_128 {R : Finset F} (P : F[X][X])
    (small : (Bivariate.swap P).natDegree < R.card)
    (zero : ∀ x ∈ R, X ^ 128 ∣ P.map (evalRingHom x)) :
    (X + C X) ^ 128 ∣ taylorAlgHom X P := by
  have u : X ^ 128 ∣ P := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    apply vanish_on _ R
    · apply lt_of_le_of_lt _ small
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [← swapCoeff, coeff_eq_zero_of_natDegree_lt hi, coeff_zero]
    · intro x hx
      have h := X_pow_dvd_iff.mp (zero x hx) j hj
      simpa using h
  simpa using _root_.map_dvd (taylorAlgHom X) u

private theorem loc_zero_128 {w : Fin 3 → Fin 3 → F[X]} (f : Frame S 128 16384 h l p)
    (rel : (∑ i, ∑ j, w i j * h ^ i.val * S.U ^ j.val * (S.e ^ 128) ^ (2 - j.val)) = 0)
    (x : F) (hx : S.J.eval x = 0 ∧ S.U.eval x = 0 ∧ S.e.eval x ≠ 0) :
    X ^ 128 ∣ (loc w S.e p h l).map (evalRingHom x) := by
  let I := Ideal.span ({(X : F[X]) ^ 128} : Set F[X])
  let A := F[X] ⧸ I
  let q : F[X] →+* A := Ideal.Quotient.mk I
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change q _ = 0
  rcases subsingleton_or_nontrivial A with hs | ht
  · exact Subsingleton.elim _ _
  letI : Nontrivial A := ht
  let σ : F →+* A := q.comp C
  let y := q X
  let a := σ x
  haveI : CharP A 2 := charP_of_injective_ringHom σ.injective 2
  have nil : y ^ (2 ^ 7) = 0 := by
    unfold y; rw [← map_pow]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
  have ev (t : F[X]) : t.eval₂ σ a = σ (t.eval x) := eval₂_at_apply _ _
  have hu : IsUnit (S.e.eval₂ σ a) := by rw [ev]; exact (isUnit_iff_ne_zero.mpr hx.2.2).map σ
  have hj : S.e.eval₂ σ a * h.eval₂ σ a = p.eval₂ σ a := by
    have z : S.J.eval₂ σ a = 0 := by rw [ev, hx.1, map_zero]
    rw [f.ej, eval₂_add, eval₂_mul, mul_comm] at z
    simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
  have hh : S.e.eval₂ σ a * h.eval₂ σ y + p.eval₂ σ a = S.e.eval₂ σ a * h.eval₂ σ (a + y) := by
    rw [f.high A σ a y, ← hj, mul_add, add_comm]
  have u : S.U.eval₂ σ (a + y) = l.eval₂ σ y * (S.e.eval₂ σ a) ^ 128 := by
    have z : S.U.eval₂ σ a = 0 := by rw [ev, hx.2.1, map_zero]
    rw [f.eu, f.len, eval₂_add, eval₂_mul, eval₂_pow, eval₂_pow] at z
    rw [f.eu, f.len, eval₂_add, eval₂_mul, eval₂_pow, eval₂_pow, f.low A σ a y,
      show (128 : ℕ) = 2 ^ 7 by decide, step_pow σ a y 7 nil, step_pow σ a y 7 nil]
    linear_combination z
  have evQ : (q.comp (mapRingHom (evalRingHom x))) = (see σ y a) := by
    ext <;> simp [see, σ, a, y]
  change (q.comp (mapRingHom (evalRingHom x))) (loc w S.e p h l) = 0
  rw [evQ, evalLoc, hh]
  apply (hu.pow 256).mul_right_inj.mp
  rw [mul_zero]
  have vv := congrArg (eval₂RingHom σ (a + y)) rel
  simp only [map_zero, map_sum, map_mul, map_pow, coe_eval₂RingHom, u,
    show (128 : ℕ) = 2 ^ 7 by decide, step_pow σ a y 7 nil] at vv
  rw [← mul_zero ((S.e.eval₂ σ a) ^ 2), ← vv]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [mul_pow, mul_pow]
  have ri := show i.val + (2 - i.val) = 2 by omega
  have rj := show j.val + (2 - j.val) = 2 by omega
  generalize (S.e.eval₂ σ a) = v
  have i2 : v ^ i.val * v ^ (2 - i.val) = v ^ 2 := by rw [← pow_add, ri]
  have j2 : (v ^ (2 ^ 7)) ^ j.val * (v ^ (2 ^ 7)) ^ (2 - j.val) = v ^ 256 := by
    rw [← pow_add, rj, ← pow_mul]; rfl
  linear_combination (w i j).eval₂ σ (a + y) * (h.eval₂ σ (a + y)) ^ i.val * (l.eval₂ σ y) ^ j.val *
    (v ^ 256 * i2 - v ^ 2 * j2)

def Independent128 (e r L : F[X]) : Prop :=
  ∀ a b c d f g h i j : F[X],
    a ^ 128 * e ^ 2 + b ^ 128 * r * e + c ^ 128 * r ^ 2 + d ^ 128 * L * e ^ 2 + f ^ 128 * L * r * e +
      g ^ 128 * L * r ^ 2 + h ^ 128 * L ^ 2 * e ^ 2 + i ^ 128 * L ^ 2 * r * e + j ^ 128 * L ^ 2 * r ^ 2 = 0 →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 ∧ i = 0 ∧ j = 0

private theorem kill_128 [PerfectRing F 2] {e r L : F[X]} (ind : Independent128 e r L)
    (a b c d f g h i j : F[X])
    (van : (X + C X) ^ 128 ∣ expand e r L a b c d f g h i j) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 ∧ i = 0 ∧ j = 0 := by
  have pass (t : ℕ) :
      residue 128 t a = 0 ∧ residue 128 t b = 0 ∧ residue 128 t c = 0 ∧
      residue 128 t d = 0 ∧ residue 128 t f = 0 ∧ residue 128 t g = 0 ∧
      residue 128 t h = 0 ∧ residue 128 t i = 0 ∧ residue 128 t j = 0 := by
    have z := uBCS_128 t van
    simp only [expand, uAkl_128, eval_add, uBCR_128] at z
    obtain ⟨a', ha⟩ := uq5_128 t a
    obtain ⟨b', hb⟩ := uq5_128 t b
    obtain ⟨c', hc⟩ := uq5_128 t c
    obtain ⟨d', hd⟩ := uq5_128 t d
    obtain ⟨f', hf⟩ := uq5_128 t f
    obtain ⟨g', hg⟩ := uq5_128 t g
    obtain ⟨h', hh⟩ := uq5_128 t h
    obtain ⟨i', hi⟩ := uq5_128 t i
    obtain ⟨j', hj⟩ := uq5_128 t j
    rw [ha, hb, hc, hd, hf, hg, hh, hi, hj] at z ⊢
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := ind a' b' c' d' f' g' h' i' j' (by
      apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R := F)))
      linear_combination z)
    simp
  have eq (v : F[X]) (z : ∀ t, residue 128 t v = 0) : v = 0 := by
    ext n; simpa using congrArg (fun p : F[X] => p.coeff n) (z (n % 128))
  exact ⟨eq a (fun t => (pass t).1), eq b (fun t => (pass t).2.1), eq c (fun t => (pass t).2.2.1),
    eq d (fun t => (pass t).2.2.2.1), eq f (fun t => (pass t).2.2.2.2.1),
    eq g (fun t => (pass t).2.2.2.2.2.1), eq h (fun t => (pass t).2.2.2.2.2.2.1),
    eq i (fun t => (pass t).2.2.2.2.2.2.2.1), eq j (fun t => (pass t).2.2.2.2.2.2.2.2)⟩

private theorem clearGrid_128 [PerfectRing F 2] {R : Finset F} (f : Frame S 128 16384 h l p)
    (rt : Joint S R) (c : ℕ) (big : 18 * c < R.card) (de : S.e.natDegree ≤ c) (dp : p.natDegree ≤ c)
    (ind : Independent128 S.e (S.e * h + p) l)
    (w : Fin 3 → Fin 3 → F[X]) (dw : ∀ i j, (w i j).natDegree ≤ 16 * c)
    (van : (∑ i, ∑ j, w i j * h ^ i.val * S.U ^ j.val * (S.e ^ 128) ^ (2 - j.val)) = 0) :
    ∀ i j, w i j = 0 := by
  have dv := allShift_128 (loc w S.e p h l) ((loc_deg dw de dp).trans_lt (by omega))
    (fun x hx => loc_zero_128 f van x (rt _ hx))
  rw [ident w f.high f.low] at dv
  obtain ⟨a, b, c0, d, u, v, g, i, j⟩ := kill_128 ind _ _ _ _ _ _ _ _ _ dv
  simp only [u, v, i, j, zero_mul, add_zero] at b c0 d g
  simp only [u, v, i, j, b, c0, d, g, zero_mul, add_zero] at a
  intro s t
  fin_cases s <;> fin_cases t <;> first | exact a | exact b | exact c0 | exact d | exact u | exact v | exact g | exact i | exact j

theorem uBCD75_128 [PerfectRing F 2] {R : Finset F} (f : Frame S 128 16384 h l p)
    (rt : Joint S R) (dh : h.natDegree = 16384)
    (ind : Independent128 S.e (S.e * h + p) l) :
    64 * R.card ≤ 262144 + 17 * S.U.natDegree := by
  let c := S.U.natDegree / 128
  by_cases small : R.card ≤ 18 * c
  · unfold c at small; omega
  have top := f.top
  have de : S.e.natDegree ≤ c := by unfold c; omega
  have dp : p.natDegree ≤ c := by unfold c; omega
  have ax := f.u4e dh (by decide) c (by omega)
  obtain ⟨_, _, pu, pv⟩ := f.pack le_rfl
  let B (z : Fin 3 × Fin 3 × Fin (16 * c + 1)) : F[X] :=
    h ^ z.1.val * S.U ^ z.2.1.val * (S.e ^ 128) ^ (2 - z.2.1.val) * X ^ z.2.2.val
  have pk (z) : Packed S 2 (2 * S.ℓ) (2 * c + 16 * c) (B z) := by
    have p1 : Packed S 2 0 (2 * c) (h ^ z.1.val) := by
      have q := (ax.1.pow (2 - z.1.val)).mul (ax.2.pow z.1.val)
      have hz : z.1.val ≤ 2 := by omega
      rw [one_pow, one_mul, mul_one, mul_one, mul_zero, mul_zero, zero_add,
        ← add_mul, Nat.sub_add_cancel hz] at q
      exact q
    have p2 : Packed S 0 (2 * S.ℓ) 0 (S.U ^ z.2.1.val * (S.e ^ 128) ^ (2 - z.2.1.val)) := by
      have q := (pu.pow z.2.1.val).mul (pv.pow (2 - z.2.1.val))
      rw [mul_zero, mul_zero, zero_add, ← add_mul, show z.2.1.val + (2 - z.2.1.val) = 2 by omega,
        f.len] at q
      rw [f.len]; exact q
    simpa only [B, add_zero, zero_add, ← mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
      (c' := 2 * c + 16 * c) (by omega)
  have deg (z) : (B z).natDegree ≤ 32768 + 2 * S.U.natDegree + 16 * c := by
    have d1 : (h ^ z.1.val).natDegree ≤ 32768 := by rw [natDegree_pow, dh]; omega
    have d2 : (S.U ^ z.2.1.val * (S.e ^ 128) ^ (2 - z.2.1.val)).natDegree ≤ 2 * S.U.natDegree := by
      apply natDegree_mul_le.trans
      rw [natDegree_pow, natDegree_pow, natDegree_pow]
      apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 128 * S.e.natDegree ≤ S.U.natDegree by omega)) _).trans
      rw [← add_mul, show z.2.1.val + (2 - z.2.1.val) = 2 by omega]
    unfold B
    rw [mul_assoc (h ^ z.1.val) (S.U ^ z.2.1.val)]
    exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow]; omega))
  have good (w : Fin 3 × Fin 3 × Fin (16 * c + 1) → F) (nz : w ≠ 0) :
      (∑ z, C (w z) * B z) ≠ 0 := by
    intro hz
    let r (i j : Fin 3) : F[X] := row (fun t : Fin (16 * c + 1) => w (i, j, t))
    have van : (∑ i, ∑ j, r i j * h ^ i.val * S.U ^ j.val * (S.e ^ 128) ^ (2 - j.val)) = 0 := by
      rw [← hz, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro i _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro j _
      unfold r row
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro t _
      unfold B; ring
    have zr := clearGrid_128 f rt c (by omega) de dp ind r (fun _ _ => row_deg _) van
    apply nz; funext ⟨i, j, t⟩
    exact row_zero (fun t : Fin (16 * c + 1) => w (i, j, t)) (zr i j) t
  have cnt : (2 * c + 16 * c + 1) * 8 < Fintype.card (Fin 3 × Fin 3 × Fin (16 * c + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; omega
  obtain ⟨Q, qn, qd, cut⟩ := interpolateWith S B 2 (2 * S.ℓ) (2 * c + 16 * c) 8 _ pk deg good
    (by rw [f.len]; decide) cnt
  have bound : Cut S ((32768 + 2 * S.U.natDegree + 16 * c) / 8) := ⟨8, by decide, Q, qn, by omega, cut⟩
  have cc := cut_card bound rt
  unfold c at cc; omega

private theorem uCTR_128 {w : Fin 4 → Fin 2 → F[X]} (f : Frame S 128 16384 h l p)
    (rel : (∑ i, ∑ j, w i j * h ^ i.val * S.U ^ j.val * (S.e ^ 128) ^ (1 - j.val)) = 0)
    (x : F) (hx : S.J.eval x = 0 ∧ S.U.eval x = 0 ∧ S.e.eval x ≠ 0) :
    X ^ 128 ∣ (loc31 w S.e p h l).map (evalRingHom x) := by
  let I := Ideal.span ({(X : F[X]) ^ 128} : Set F[X])
  let A := F[X] ⧸ I
  let q : F[X] →+* A := Ideal.Quotient.mk I
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change q _ = 0
  rcases subsingleton_or_nontrivial A with hs | ht
  · exact Subsingleton.elim _ _
  letI : Nontrivial A := ht
  let σ : F →+* A := q.comp C
  let y := q X
  let a := σ x
  haveI : CharP A 2 := charP_of_injective_ringHom σ.injective 2
  have nil : y ^ (2 ^ 7) = 0 := by
    unfold y; rw [← map_pow]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
  have ev (t : F[X]) : t.eval₂ σ a = σ (t.eval x) := eval₂_at_apply _ _
  have hu : IsUnit (S.e.eval₂ σ a) := by rw [ev]; exact (isUnit_iff_ne_zero.mpr hx.2.2).map σ
  have hj : S.e.eval₂ σ a * h.eval₂ σ a = p.eval₂ σ a := by
    have z : S.J.eval₂ σ a = 0 := by rw [ev, hx.1, map_zero]
    rw [f.ej, eval₂_add, eval₂_mul, mul_comm] at z
    simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
  have hh : S.e.eval₂ σ a * h.eval₂ σ y + p.eval₂ σ a = S.e.eval₂ σ a * h.eval₂ σ (a + y) := by
    rw [f.high A σ a y, ← hj, mul_add, add_comm]
  have u : S.U.eval₂ σ (a + y) = l.eval₂ σ y * (S.e.eval₂ σ a) ^ 128 := by
    have z : S.U.eval₂ σ a = 0 := by rw [ev, hx.2.1, map_zero]
    rw [f.eu, f.len, eval₂_add, eval₂_mul, eval₂_pow, eval₂_pow] at z
    rw [f.eu, f.len, eval₂_add, eval₂_mul, eval₂_pow, eval₂_pow, f.low A σ a y,
      show (128 : ℕ) = 2 ^ 7 by decide, step_pow σ a y 7 nil, step_pow σ a y 7 nil]
    linear_combination z
  have evQ : (q.comp (mapRingHom (evalRingHom x))) = (see σ y a) := by
    ext <;> simp [see, σ, a, y]
  change (q.comp (mapRingHom (evalRingHom x))) (loc31 w S.e p h l) = 0
  rw [evQ, uCAs, hh]
  apply (hu.pow 128).mul_right_inj.mp
  rw [mul_zero]
  have vv := congrArg (eval₂RingHom σ (a + y)) rel
  simp only [map_zero, map_sum, map_mul, map_pow, coe_eval₂RingHom, u,
    show (128 : ℕ) = 2 ^ 7 by decide, step_pow σ a y 7 nil] at vv
  rw [← mul_zero ((S.e.eval₂ σ a) ^ 3), ← vv]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [mul_pow, mul_pow]
  have ri := show i.val + (3 - i.val) = 3 by omega
  have rj := show j.val + (1 - j.val) = 1 by omega
  generalize (S.e.eval₂ σ a) = v
  have i2 : v ^ i.val * v ^ (3 - i.val) = v ^ 3 := by rw [← pow_add, ri]
  have j2 : (v ^ (2 ^ 7)) ^ j.val * (v ^ (2 ^ 7)) ^ (1 - j.val) = v ^ 128 := by
    rw [← pow_add, rj, ← pow_mul]; rfl
  linear_combination (w i j).eval₂ σ (a + y) * (h.eval₂ σ (a + y)) ^ i.val * (l.eval₂ σ y) ^ j.val *
    (v ^ 128 * i2 - v ^ 3 * j2)

def u56_128 (e r L : F[X]) : Prop :=
  ∀ a b c d f g h i : F[X],
    a ^ 128 * e ^ 3 + b ^ 128 * r * e ^ 2 + c ^ 128 * r ^ 2 * e + d ^ 128 * r ^ 3 +
      f ^ 128 * L * e ^ 3 + g ^ 128 * L * r * e ^ 2 + h ^ 128 * L * r ^ 2 * e + i ^ 128 * L * r ^ 3 = 0 →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 ∧ i = 0

private theorem kill31_128 [PerfectRing F 2] {e r L : F[X]} (ind : u56_128 e r L)
    (a b c d f g h i : F[X])
    (van : (X + C X) ^ 128 ∣ uATM e r L a b c d f g h i) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 ∧ i = 0 := by
  have pass (t : ℕ) :
      residue 128 t a = 0 ∧ residue 128 t b = 0 ∧ residue 128 t c = 0 ∧
      residue 128 t d = 0 ∧ residue 128 t f = 0 ∧ residue 128 t g = 0 ∧
      residue 128 t h = 0 ∧ residue 128 t i = 0 := by
    have z := uBCS_128 t van
    simp only [uATM, uAkl_128, eval_add, uBCR_128] at z
    obtain ⟨a', ha⟩ := uq5_128 t a
    obtain ⟨b', hb⟩ := uq5_128 t b
    obtain ⟨c', hc⟩ := uq5_128 t c
    obtain ⟨d', hd⟩ := uq5_128 t d
    obtain ⟨f', hf⟩ := uq5_128 t f
    obtain ⟨g', hg⟩ := uq5_128 t g
    obtain ⟨h', hh⟩ := uq5_128 t h
    obtain ⟨i', hi⟩ := uq5_128 t i
    rw [ha, hb, hc, hd, hf, hg, hh, hi] at z ⊢
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := ind a' b' c' d' f' g' h' i' (by
      apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R := F)))
      linear_combination z)
    simp
  have eq (v : F[X]) (z : ∀ t, residue 128 t v = 0) : v = 0 := by
    ext n; simpa using congrArg (fun p : F[X] => p.coeff n) (z (n % 128))
  exact ⟨eq a (fun t => (pass t).1), eq b (fun t => (pass t).2.1), eq c (fun t => (pass t).2.2.1),
    eq d (fun t => (pass t).2.2.2.1), eq f (fun t => (pass t).2.2.2.2.1),
    eq g (fun t => (pass t).2.2.2.2.2.1), eq h (fun t => (pass t).2.2.2.2.2.2.1),
    eq i (fun t => (pass t).2.2.2.2.2.2.2)⟩

private theorem uBdg_128 [PerfectRing F 2] {R : Finset F} (f : Frame S 128 16384 h l p)
    (rt : Joint S R) (c : ℕ) (big : 24 * c < R.card) (de : S.e.natDegree ≤ c) (dp : p.natDegree ≤ c)
    (ind : u56_128 S.e (S.e * h + p) l)
    (w : Fin 4 → Fin 2 → F[X]) (dw : ∀ i j, (w i j).natDegree ≤ 21 * c)
    (van : (∑ i, ∑ j, w i j * h ^ i.val * S.U ^ j.val * (S.e ^ 128) ^ (1 - j.val)) = 0) :
    ∀ i j, w i j = 0 := by
  have dv := allShift_128 (loc31 w S.e p h l) ((uCTQ dw de dp).trans_lt (by omega))
    (fun x hx => uCTR_128 f van x (rt _ hx))
  rw [uCN6 w f.high f.low] at dv
  obtain ⟨a, b, c0, d, u, v, g, i⟩ := kill31_128 ind _ _ _ _ _ _ _ _ dv
  simp only [i, zero_mul, add_zero] at d v g
  simp only [i, d, v, g, zero_mul, add_zero] at b c0 u
  simp only [i, d, v, g, b, c0, u, zero_mul, add_zero] at a
  intro s t
  fin_cases s <;> fin_cases t <;> first | exact a | exact b | exact c0 | exact d | exact u | exact v | exact g | exact i

theorem uBCA75_128 [PerfectRing F 2] {R : Finset F} (f : Frame S 128 16384 h l p)
    (rt : Joint S R) (dh : h.natDegree = 16384) (hi : S.U.natDegree ≤ 32768)
    (ind : u56_128 S.e (S.e * h + p) l) :
    896 * R.card ≤ 6291456 + 149 * S.U.natDegree := by
  let c := S.U.natDegree / 128
  by_cases small : R.card ≤ 24 * c
  · unfold c at small; omega
  have top := f.top
  have de : S.e.natDegree ≤ c := by unfold c; omega
  have dp : p.natDegree ≤ c := by unfold c; omega
  have ax := f.u4e dh (by decide) c (by omega)
  obtain ⟨_, _, pu, pv⟩ := f.pack le_rfl
  let B (z : Fin 4 × Fin 2 × Fin (21 * c + 1)) : F[X] :=
    h ^ z.1.val * S.U ^ z.2.1.val * (S.e ^ 128) ^ (1 - z.2.1.val) * X ^ z.2.2.val
  have pk (z) : Packed S 3 (1 * S.ℓ) (3 * c + 21 * c) (B z) := by
    have p1 : Packed S 3 0 (3 * c) (h ^ z.1.val) := by
      have q := (ax.1.pow (3 - z.1.val)).mul (ax.2.pow z.1.val)
      have hz : z.1.val ≤ 3 := by omega
      rw [one_pow, one_mul, mul_one, mul_one, mul_zero, mul_zero, zero_add,
        ← add_mul, Nat.sub_add_cancel hz] at q
      exact q
    have p2 : Packed S 0 (1 * S.ℓ) 0 (S.U ^ z.2.1.val * (S.e ^ 128) ^ (1 - z.2.1.val)) := by
      have q := (pu.pow z.2.1.val).mul (pv.pow (1 - z.2.1.val))
      rw [mul_zero, mul_zero, zero_add, ← add_mul, show z.2.1.val + (1 - z.2.1.val) = 1 by omega,
        f.len] at q
      rw [f.len]; exact q
    simpa only [B, add_zero, zero_add, ← mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
      (c' := 3 * c + 21 * c) (by omega)
  have deg (z) : (B z).natDegree ≤ 49152 + 1 * S.U.natDegree + 21 * c := by
    have d1 : (h ^ z.1.val).natDegree ≤ 49152 := by rw [natDegree_pow, dh]; omega
    have d2 : (S.U ^ z.2.1.val * (S.e ^ 128) ^ (1 - z.2.1.val)).natDegree ≤ 1 * S.U.natDegree := by
      apply natDegree_mul_le.trans
      rw [natDegree_pow, natDegree_pow, natDegree_pow]
      apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 128 * S.e.natDegree ≤ S.U.natDegree by omega)) _).trans
      rw [← add_mul, show z.2.1.val + (1 - z.2.1.val) = 1 by omega]
    unfold B
    rw [mul_assoc (h ^ z.1.val) (S.U ^ z.2.1.val)]
    exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow]; omega))
  have good (w : Fin 4 × Fin 2 × Fin (21 * c + 1) → F) (nz : w ≠ 0) :
      (∑ z, C (w z) * B z) ≠ 0 := by
    intro hz
    let r (i : Fin 4) (j : Fin 2) : F[X] := row (fun t : Fin (21 * c + 1) => w (i, j, t))
    have van : (∑ i, ∑ j, r i j * h ^ i.val * S.U ^ j.val * (S.e ^ 128) ^ (1 - j.val)) = 0 := by
      rw [← hz, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro i _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro j _
      unfold r row
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro t _
      unfold B; ring
    have zr := uBdg_128 f rt c (by omega) de dp ind r (fun _ _ => row_deg _) van
    apply nz; funext ⟨i, j, t⟩
    exact row_zero (fun t : Fin (21 * c + 1) => w (i, j, t)) (zr i j) t
  have cnt : (3 * c + 21 * c + 1) * 7 < Fintype.card (Fin 4 × Fin 2 × Fin (21 * c + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; omega
  obtain ⟨Q, qn, qd, cut⟩ := interpolateWith S B 3 (1 * S.ℓ) (3 * c + 21 * c) 7 _ pk deg good
    (by rw [f.len]; decide) cnt
  have bound : Cut S ((49152 + 1 * S.U.natDegree + 21 * c) / 7) := ⟨7, by decide, Q, qn, by omega, cut⟩
  have cc := cut_card bound rt
  unfold c at cc; omega


-- === 64.76 Director Overlay: 3x4 grid (P=256 and P=128) ===
private def loc34 (w : Fin 3 → Fin 4 → F[X]) (e p h l : F[X]) : F[X][X] :=
  ∑ i, ∑ j, step (w i j) * (C e * here h + C p) ^ i.val * C e ^ (2 - i.val) * here l ^ j.val

private theorem loc34_deg {w : Fin 3 → Fin 4 → F[X]} {e : F[X]} {k d : ℕ}
    (dw : ∀ i j, (w i j).natDegree ≤ k) (de : e.natDegree ≤ d) (dp : p.natDegree ≤ d) :
    (Bivariate.swap (loc34 w e p h l)).natDegree ≤ k + 2 * d := by
  simp only [loc34, map_sum, map_mul, map_add, map_pow, swapStep, swapHere, Bivariate.swap_C]
  apply natDegree_sum_le_of_forall_le; intro i _
  apply natDegree_sum_le_of_forall_le; intro j _
  have m : (here e * C h + here p).natDegree ≤ d :=
    (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans
      (by rw [natDegree_C, add_zero]; exact (here_deg e).trans de)) ((here_deg p).trans dp))
  apply natDegree_mul_le.trans
  rw [natDegree_pow, natDegree_C, mul_zero, add_zero]
  apply natDegree_mul_le.trans
  rw [natDegree_pow]
  apply (Nat.add_le_add natDegree_mul_le (Nat.mul_le_mul_left _ ((here_deg e).trans de))).trans
  rw [natDegree_pow]
  apply (Nat.add_le_add_right (Nat.add_le_add ((step_deg _).trans (dw i j)) (Nat.mul_le_mul_left _ m)) _).trans
  rw [add_assoc, ← add_mul, show i.val + (2 - i.val) = 2 by omega]

private theorem evalLoc34 {A : Type} [CommRing A] (σ : F →+* A) (x y : A)
    (w : Fin 3 → Fin 4 → F[X]) (e p h l : F[X]) :
    see σ y x (loc34 w e p h l) =
    ∑ i, ∑ j, (w i j).eval₂ σ (x + y) * (e.eval₂ σ x * h.eval₂ σ y + p.eval₂ σ x) ^ i.val *
      (e.eval₂ σ x) ^ (2 - i.val) * (l.eval₂ σ y) ^ j.val := by
  simp only [loc34, map_sum, map_mul, map_add, map_pow, see_here, see_step, see_eval, add_comm]

private theorem loc34_zero {w : Fin 3 → Fin 4 → F[X]} (f : Frame S 256 8192 h l p)
    (rel : (∑ i, ∑ j, w i j * h ^ i.val * S.U ^ j.val * (S.e ^ 256) ^ (3 - j.val)) = 0)
    (x : F) (hx : S.J.eval x = 0 ∧ S.U.eval x = 0 ∧ S.e.eval x ≠ 0) :
    X ^ 256 ∣ (loc34 w S.e p h l).map (evalRingHom x) := by
  let I := Ideal.span ({(X : F[X]) ^ 256} : Set F[X])
  let A := F[X] ⧸ I
  let q : F[X] →+* A := Ideal.Quotient.mk I
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change q _ = 0
  rcases subsingleton_or_nontrivial A with hs | ht
  · exact Subsingleton.elim _ _
  letI : Nontrivial A := ht
  let σ : F →+* A := q.comp C
  let y := q X
  let a := σ x
  haveI : CharP A 2 := charP_of_injective_ringHom σ.injective 2
  have nil : y ^ (2 ^ 8) = 0 := by
    unfold y; rw [← map_pow]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
  have ev (t : F[X]) : t.eval₂ σ a = σ (t.eval x) := eval₂_at_apply _ _
  have hu : IsUnit (S.e.eval₂ σ a) := by rw [ev]; exact (isUnit_iff_ne_zero.mpr hx.2.2).map σ
  have hj : S.e.eval₂ σ a * h.eval₂ σ a = p.eval₂ σ a := by
    have z : S.J.eval₂ σ a = 0 := by rw [ev, hx.1, map_zero]
    rw [f.ej, eval₂_add, eval₂_mul, mul_comm] at z
    simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
  have hh : S.e.eval₂ σ a * h.eval₂ σ y + p.eval₂ σ a = S.e.eval₂ σ a * h.eval₂ σ (a + y) := by
    rw [f.high A σ a y, ← hj, mul_add, add_comm]
  have u : S.U.eval₂ σ (a + y) = l.eval₂ σ y * (S.e.eval₂ σ a) ^ 256 := by
    have z : S.U.eval₂ σ a = 0 := by rw [ev, hx.2.1, map_zero]
    rw [f.eu, f.len, eval₂_add, eval₂_mul, eval₂_pow, eval₂_pow] at z
    rw [f.eu, f.len, eval₂_add, eval₂_mul, eval₂_pow, eval₂_pow, f.low A σ a y,
      show (256 : ℕ) = 2 ^ 8 by decide, step_pow σ a y 8 nil, step_pow σ a y 8 nil]
    linear_combination z
  have evQ : (q.comp (mapRingHom (evalRingHom x))) = (see σ y a) := by
    ext <;> simp [see, σ, a, y]
  change (q.comp (mapRingHom (evalRingHom x))) (loc34 w S.e p h l) = 0
  rw [evQ, evalLoc34, hh]
  apply (hu.pow 768).mul_right_inj.mp
  rw [mul_zero]
  have vv := congrArg (eval₂RingHom σ (a + y)) rel
  simp only [map_zero, map_sum, map_mul, map_pow, coe_eval₂RingHom, u,
    show (256 : ℕ) = 2 ^ 8 by decide, step_pow σ a y 8 nil] at vv
  rw [← mul_zero ((S.e.eval₂ σ a) ^ 2), ← vv]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [mul_pow, mul_pow]
  have ri := show i.val + (2 - i.val) = 2 by omega
  have rj := show j.val + (3 - j.val) = 3 by omega
  generalize (S.e.eval₂ σ a) = v
  have i2 : v ^ i.val * v ^ (2 - i.val) = v ^ 2 := by rw [← pow_add, ri]
  have j2 : (v ^ (2 ^ 8)) ^ j.val * (v ^ (2 ^ 8)) ^ (3 - j.val) = v ^ 768 := by
    rw [← pow_add, rj, ← pow_mul]; rfl
  linear_combination (w i j).eval₂ σ (a + y) * (h.eval₂ σ (a + y)) ^ i.val * (l.eval₂ σ y) ^ j.val *
    (v ^ 768 * i2 - v ^ 2 * j2)

def Independent34 (e r L : F[X]) : Prop :=
  ∀ a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : F[X],
    a₀ ^ 256 * e ^ 2 + b₀ ^ 256 * r * e + c₀ ^ 256 * r ^ 2 +
    a₁ ^ 256 * L * e ^ 2 + b₁ ^ 256 * L * r * e + c₁ ^ 256 * L * r ^ 2 +
    a₂ ^ 256 * L ^ 2 * e ^ 2 + b₂ ^ 256 * L ^ 2 * r * e + c₂ ^ 256 * L ^ 2 * r ^ 2 +
    a₃ ^ 256 * L ^ 3 * e ^ 2 + b₃ ^ 256 * L ^ 3 * r * e + c₃ ^ 256 * L ^ 3 * r ^ 2 = 0 →
    a₀ = 0 ∧ b₀ = 0 ∧ c₀ = 0 ∧ a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧
    a₂ = 0 ∧ b₂ = 0 ∧ c₂ = 0 ∧ a₃ = 0 ∧ b₃ = 0 ∧ c₃ = 0

private def expand34 (e r L a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : F[X]) : F[X][X] :=
  C (e ^ 2) * here a₀ + C (r * e) * here b₀ + C (r ^ 2) * here c₀ +
  C (L * e ^ 2) * here a₁ + C (L * r * e) * here b₁ + C (L * r ^ 2) * here c₁ +
  C (L ^ 2 * e ^ 2) * here a₂ + C (L ^ 2 * r * e) * here b₂ + C (L ^ 2 * r ^ 2) * here c₂ +
  C (L ^ 3 * e ^ 2) * here a₃ + C (L ^ 3 * r * e) * here b₃ + C (L ^ 3 * r ^ 2) * here c₃

private theorem kill34 [PerfectRing F 2] {e r L : F[X]} (ind : Independent34 e r L)
    (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : F[X])
    (van : (X + C X) ^ 256 ∣ expand34 e r L a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃) :
    a₀ = 0 ∧ b₀ = 0 ∧ c₀ = 0 ∧ a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧
    a₂ = 0 ∧ b₂ = 0 ∧ c₂ = 0 ∧ a₃ = 0 ∧ b₃ = 0 ∧ c₃ = 0 := by
  have pass (t : ℕ) :
      residue 256 t a₀ = 0 ∧ residue 256 t b₀ = 0 ∧ residue 256 t c₀ = 0 ∧
      residue 256 t a₁ = 0 ∧ residue 256 t b₁ = 0 ∧ residue 256 t c₁ = 0 ∧
      residue 256 t a₂ = 0 ∧ residue 256 t b₂ = 0 ∧ residue 256 t c₂ = 0 ∧
      residue 256 t a₃ = 0 ∧ residue 256 t b₃ = 0 ∧ residue 256 t c₃ = 0 := by
    have z := uBCS t van
    simp only [expand34, uAkl, eval_add, uBCR] at z
    obtain ⟨x0, hx0⟩ := uq5 t a₀; obtain ⟨y0, hy0⟩ := uq5 t b₀; obtain ⟨z0, hz0⟩ := uq5 t c₀
    obtain ⟨x1, hx1⟩ := uq5 t a₁; obtain ⟨y1, hy1⟩ := uq5 t b₁; obtain ⟨z1, hz1⟩ := uq5 t c₁
    obtain ⟨x2, hx2⟩ := uq5 t a₂; obtain ⟨y2, hy2⟩ := uq5 t b₂; obtain ⟨z2, hz2⟩ := uq5 t c₂
    obtain ⟨x3, hx3⟩ := uq5 t a₃; obtain ⟨y3, hy3⟩ := uq5 t b₃; obtain ⟨z3, hz3⟩ := uq5 t c₃
    rw [hx0, hy0, hz0, hx1, hy1, hz1, hx2, hy2, hz2, hx3, hy3, hz3] at z ⊢
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      ind x0 y0 z0 x1 y1 z1 x2 y2 z2 x3 y3 z3 (by
        apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R := F)))
        linear_combination z)
    simp
  have eq (v : F[X]) (z : ∀ t, residue 256 t v = 0) : v = 0 := by
    ext n; simpa using congrArg (fun p : F[X] => p.coeff n) (z (n % 256))
  exact ⟨eq a₀ (fun t => (pass t).1), eq b₀ (fun t => (pass t).2.1),
    eq c₀ (fun t => (pass t).2.2.1), eq a₁ (fun t => (pass t).2.2.2.1),
    eq b₁ (fun t => (pass t).2.2.2.2.1), eq c₁ (fun t => (pass t).2.2.2.2.2.1),
    eq a₂ (fun t => (pass t).2.2.2.2.2.2.1), eq b₂ (fun t => (pass t).2.2.2.2.2.2.2.1),
    eq c₂ (fun t => (pass t).2.2.2.2.2.2.2.2.1), eq a₃ (fun t => (pass t).2.2.2.2.2.2.2.2.2.1),
    eq b₃ (fun t => (pass t).2.2.2.2.2.2.2.2.2.2.1), eq c₃ (fun t => (pass t).2.2.2.2.2.2.2.2.2.2.2)⟩

private theorem ident34 {e : F[X]} (w : Fin 3 → Fin 4 → F[X]) (hh : AddPoly h) (ll : AddPoly l) :
    taylorAlgHom X (loc34 w e p h l) =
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
    have h2 : (2 : F[X][X]) = 0 := CharTwo.two_eq_zero
    have h3 : (3 : F[X][X]) = 1 := by linear_combination h2
    calc (a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 := by ring
      _ = a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 := by rw [h3]; ring
  simp only [loc34, map_sum, map_mul, map_add, map_pow, ct, undo, spread _ hh, spread _ ll,
    Fin.sum_univ_three, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 by decide, Nat.sub_zero,
    show (2 : ℕ) - 1 = 1 by decide, Nat.sub_self, pow_zero, pow_one, mul_one, p3]
  simp only [expand34, here, map_add, map_mul, map_pow, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, add_pow_char _ _ 2]
  ring_nf
  simp only [CharTwo.two_eq_zero, mul_zero, add_zero, zero_add]

private theorem clearGrid34 [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
    (rt : Joint S R) (c : ℕ) (big : 24 * c < R.card) (de : S.e.natDegree ≤ c) (dp : p.natDegree ≤ c)
    (ind : Independent34 S.e (S.e * h + p) l)
    (w : Fin 3 → Fin 4 → F[X]) (dw : ∀ i j, (w i j).natDegree ≤ 22 * c)
    (van : (∑ i, ∑ j, w i j * h ^ i.val * S.U ^ j.val * (S.e ^ 256) ^ (3 - j.val)) = 0) :
    ∀ i j, w i j = 0 := by
  have dv := allShift (loc34 w S.e p h l) ((loc34_deg dw de dp).trans_lt (by omega))
    (fun x hx => loc34_zero f van x (rt _ hx))
  rw [ident34 w f.high f.low] at dv
  obtain ⟨a0, b0, c0, a1, b1, c1, a2, b2, c2, a3, b3, c3⟩ :=
    kill34 ind _ _ _ _ _ _ _ _ _ _ _ _ dv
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
    1408 * R.card ≤ 2097152 + 395 * S.U.natDegree := by
  let c := S.U.natDegree / 256
  by_cases small : R.card ≤ 24 * c
  · unfold c at small; omega
  have top := f.top
  have de : S.e.natDegree ≤ c := by unfold c; omega
  have dp : p.natDegree ≤ c := by unfold c; omega
  have ax := f.u4e dh (by decide) c (by omega)
  obtain ⟨_, _, pu, pv⟩ := f.pack le_rfl
  let B (z : Fin 3 × Fin 4 × Fin (22 * c + 1)) : F[X] :=
    h ^ z.1.val * S.U ^ z.2.1.val * (S.e ^ 256) ^ (3 - z.2.1.val) * X ^ z.2.2.val
  have pk (z) : Packed S 2 (3 * S.ℓ) (2 * c + 22 * c) (B z) := by
    have p1 : Packed S 2 0 (2 * c) (h ^ z.1.val) := by
      have q := (ax.1.pow (2 - z.1.val)).mul (ax.2.pow z.1.val)
      have hz : z.1.val ≤ 2 := by omega
      rw [one_pow, one_mul, mul_one, mul_one, mul_zero, mul_zero, zero_add,
        ← add_mul, Nat.sub_add_cancel hz] at q
      exact q
    have p2 : Packed S 0 (3 * S.ℓ) 0 (S.U ^ z.2.1.val * (S.e ^ 256) ^ (3 - z.2.1.val)) := by
      have q := (pu.pow z.2.1.val).mul (pv.pow (3 - z.2.1.val))
      rw [mul_zero, mul_zero, zero_add, ← add_mul, show z.2.1.val + (3 - z.2.1.val) = 3 by omega,
        f.len] at q
      rw [f.len]; exact q
    simpa only [B, add_zero, zero_add, ← mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
      (c' := 2 * c + 22 * c) (by omega)
  have deg (z) : (B z).natDegree ≤ 16384 + 3 * S.U.natDegree + 22 * c := by
    have d1 : (h ^ z.1.val).natDegree ≤ 16384 := by rw [natDegree_pow, dh]; omega
    have d2 : (S.U ^ z.2.1.val * (S.e ^ 256) ^ (3 - z.2.1.val)).natDegree ≤ 3 * S.U.natDegree := by
      apply natDegree_mul_le.trans
      rw [natDegree_pow, natDegree_pow, natDegree_pow]
      apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256 * S.e.natDegree ≤ S.U.natDegree by omega)) _).trans
      rw [← add_mul, show z.2.1.val + (3 - z.2.1.val) = 3 by omega]
    unfold B
    rw [mul_assoc (h ^ z.1.val) (S.U ^ z.2.1.val)]
    exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow]; omega))
  have good (w : Fin 3 × Fin 4 × Fin (22 * c + 1) → F) (nz : w ≠ 0) :
      (∑ z, C (w z) * B z) ≠ 0 := by
    intro hz
    let r (i : Fin 3) (j : Fin 4) : F[X] := row (fun t : Fin (22 * c + 1) => w (i, j, t))
    have van : (∑ i, ∑ j, r i j * h ^ i.val * S.U ^ j.val * (S.e ^ 256) ^ (3 - j.val)) = 0 := by
      rw [← hz, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro i _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro j _
      unfold r row
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro t _
      unfold B; ring
    have zr := clearGrid34 f rt c (by omega) de dp ind r (fun _ _ => row_deg _) van
    apply nz; funext ⟨i, j, t⟩
    exact row_zero (fun t : Fin (22 * c + 1) => w (i, j, t)) (zr i j) t
  have cnt : (2 * c + 22 * c + 1) * 11 < Fintype.card (Fin 3 × Fin 4 × Fin (22 * c + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; omega
  obtain ⟨Q, qn, qd, cut⟩ := interpolateWith S B 2 (3 * S.ℓ) (2 * c + 22 * c) 11 _ pk deg good
    (by rw [f.len]; decide) cnt
  have bound : Cut S ((16384 + 3 * S.U.natDegree + 22 * c) / 11) := ⟨11, by decide, Q, qn, by omega, cut⟩
  have cc := cut_card bound rt
  unfold c at cc; omega

private theorem loc34_zero_128 {w : Fin 3 → Fin 4 → F[X]} (f : Frame S 128 16384 h l p)
    (rel : (∑ i, ∑ j, w i j * h ^ i.val * S.U ^ j.val * (S.e ^ 128) ^ (3 - j.val)) = 0)
    (x : F) (hx : S.J.eval x = 0 ∧ S.U.eval x = 0 ∧ S.e.eval x ≠ 0) :
    X ^ 128 ∣ (loc34 w S.e p h l).map (evalRingHom x) := by
  let I := Ideal.span ({(X : F[X]) ^ 128} : Set F[X])
  let A := F[X] ⧸ I
  let q : F[X] →+* A := Ideal.Quotient.mk I
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change q _ = 0
  rcases subsingleton_or_nontrivial A with hs | ht
  · exact Subsingleton.elim _ _
  letI : Nontrivial A := ht
  let σ : F →+* A := q.comp C
  let y := q X
  let a := σ x
  haveI : CharP A 2 := charP_of_injective_ringHom σ.injective 2
  have nil : y ^ (2 ^ 7) = 0 := by
    unfold y; rw [← map_pow]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
  have ev (t : F[X]) : t.eval₂ σ a = σ (t.eval x) := eval₂_at_apply _ _
  have hu : IsUnit (S.e.eval₂ σ a) := by rw [ev]; exact (isUnit_iff_ne_zero.mpr hx.2.2).map σ
  have hj : S.e.eval₂ σ a * h.eval₂ σ a = p.eval₂ σ a := by
    have z : S.J.eval₂ σ a = 0 := by rw [ev, hx.1, map_zero]
    rw [f.ej, eval₂_add, eval₂_mul, mul_comm] at z
    simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
  have hh : S.e.eval₂ σ a * h.eval₂ σ y + p.eval₂ σ a = S.e.eval₂ σ a * h.eval₂ σ (a + y) := by
    rw [f.high A σ a y, ← hj, mul_add, add_comm]
  have u : S.U.eval₂ σ (a + y) = l.eval₂ σ y * (S.e.eval₂ σ a) ^ 128 := by
    have z : S.U.eval₂ σ a = 0 := by rw [ev, hx.2.1, map_zero]
    rw [f.eu, f.len, eval₂_add, eval₂_mul, eval₂_pow, eval₂_pow] at z
    rw [f.eu, f.len, eval₂_add, eval₂_mul, eval₂_pow, eval₂_pow, f.low A σ a y,
      show (128 : ℕ) = 2 ^ 7 by decide, step_pow σ a y 7 nil, step_pow σ a y 7 nil]
    linear_combination z
  have evQ : (q.comp (mapRingHom (evalRingHom x))) = (see σ y a) := by
    ext <;> simp [see, σ, a, y]
  change (q.comp (mapRingHom (evalRingHom x))) (loc34 w S.e p h l) = 0
  rw [evQ, evalLoc34, hh]
  apply (hu.pow 384).mul_right_inj.mp
  rw [mul_zero]
  have vv := congrArg (eval₂RingHom σ (a + y)) rel
  simp only [map_zero, map_sum, map_mul, map_pow, coe_eval₂RingHom, u,
    show (128 : ℕ) = 2 ^ 7 by decide, step_pow σ a y 7 nil] at vv
  rw [← mul_zero ((S.e.eval₂ σ a) ^ 2), ← vv]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [mul_pow, mul_pow]
  have ri := show i.val + (2 - i.val) = 2 by omega
  have rj := show j.val + (3 - j.val) = 3 by omega
  generalize (S.e.eval₂ σ a) = v
  have i2 : v ^ i.val * v ^ (2 - i.val) = v ^ 2 := by rw [← pow_add, ri]
  have j2 : (v ^ (2 ^ 7)) ^ j.val * (v ^ (2 ^ 7)) ^ (3 - j.val) = v ^ 384 := by
    rw [← pow_add, rj, ← pow_mul]; rfl
  linear_combination (w i j).eval₂ σ (a + y) * (h.eval₂ σ (a + y)) ^ i.val * (l.eval₂ σ y) ^ j.val *
    (v ^ 384 * i2 - v ^ 2 * j2)

def Independent34_128 (e r L : F[X]) : Prop :=
  ∀ a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : F[X],
    a₀ ^ 128 * e ^ 2 + b₀ ^ 128 * r * e + c₀ ^ 128 * r ^ 2 +
    a₁ ^ 128 * L * e ^ 2 + b₁ ^ 128 * L * r * e + c₁ ^ 128 * L * r ^ 2 +
    a₂ ^ 128 * L ^ 2 * e ^ 2 + b₂ ^ 128 * L ^ 2 * r * e + c₂ ^ 128 * L ^ 2 * r ^ 2 +
    a₃ ^ 128 * L ^ 3 * e ^ 2 + b₃ ^ 128 * L ^ 3 * r * e + c₃ ^ 128 * L ^ 3 * r ^ 2 = 0 →
    a₀ = 0 ∧ b₀ = 0 ∧ c₀ = 0 ∧ a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧
    a₂ = 0 ∧ b₂ = 0 ∧ c₂ = 0 ∧ a₃ = 0 ∧ b₃ = 0 ∧ c₃ = 0

private theorem kill34_128 [PerfectRing F 2] {e r L : F[X]} (ind : Independent34_128 e r L)
    (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : F[X])
    (van : (X + C X) ^ 128 ∣ expand34 e r L a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃) :
    a₀ = 0 ∧ b₀ = 0 ∧ c₀ = 0 ∧ a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧
    a₂ = 0 ∧ b₂ = 0 ∧ c₂ = 0 ∧ a₃ = 0 ∧ b₃ = 0 ∧ c₃ = 0 := by
  have pass (t : ℕ) :
      residue 128 t a₀ = 0 ∧ residue 128 t b₀ = 0 ∧ residue 128 t c₀ = 0 ∧
      residue 128 t a₁ = 0 ∧ residue 128 t b₁ = 0 ∧ residue 128 t c₁ = 0 ∧
      residue 128 t a₂ = 0 ∧ residue 128 t b₂ = 0 ∧ residue 128 t c₂ = 0 ∧
      residue 128 t a₃ = 0 ∧ residue 128 t b₃ = 0 ∧ residue 128 t c₃ = 0 := by
    have z := uBCS_128 t van
    simp only [expand34, uAkl_128, eval_add, uBCR_128] at z
    obtain ⟨x0, hx0⟩ := uq5_128 t a₀; obtain ⟨y0, hy0⟩ := uq5_128 t b₀; obtain ⟨z0, hz0⟩ := uq5_128 t c₀
    obtain ⟨x1, hx1⟩ := uq5_128 t a₁; obtain ⟨y1, hy1⟩ := uq5_128 t b₁; obtain ⟨z1, hz1⟩ := uq5_128 t c₁
    obtain ⟨x2, hx2⟩ := uq5_128 t a₂; obtain ⟨y2, hy2⟩ := uq5_128 t b₂; obtain ⟨z2, hz2⟩ := uq5_128 t c₂
    obtain ⟨x3, hx3⟩ := uq5_128 t a₃; obtain ⟨y3, hy3⟩ := uq5_128 t b₃; obtain ⟨z3, hz3⟩ := uq5_128 t c₃
    rw [hx0, hy0, hz0, hx1, hy1, hz1, hx2, hy2, hz2, hx3, hy3, hz3] at z ⊢
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      ind x0 y0 z0 x1 y1 z1 x2 y2 z2 x3 y3 z3 (by
        apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R := F)))
        linear_combination z)
    simp
  have eq (v : F[X]) (z : ∀ t, residue 128 t v = 0) : v = 0 := by
    ext n; simpa using congrArg (fun p : F[X] => p.coeff n) (z (n % 128))
  exact ⟨eq a₀ (fun t => (pass t).1), eq b₀ (fun t => (pass t).2.1),
    eq c₀ (fun t => (pass t).2.2.1), eq a₁ (fun t => (pass t).2.2.2.1),
    eq b₁ (fun t => (pass t).2.2.2.2.1), eq c₁ (fun t => (pass t).2.2.2.2.2.1),
    eq a₂ (fun t => (pass t).2.2.2.2.2.2.1), eq b₂ (fun t => (pass t).2.2.2.2.2.2.2.1),
    eq c₂ (fun t => (pass t).2.2.2.2.2.2.2.2.1), eq a₃ (fun t => (pass t).2.2.2.2.2.2.2.2.2.1),
    eq b₃ (fun t => (pass t).2.2.2.2.2.2.2.2.2.2.1), eq c₃ (fun t => (pass t).2.2.2.2.2.2.2.2.2.2.2)⟩

private theorem clearGrid34_128 [PerfectRing F 2] {R : Finset F} (f : Frame S 128 16384 h l p)
    (rt : Joint S R) (c : ℕ) (big : 24 * c < R.card) (de : S.e.natDegree ≤ c) (dp : p.natDegree ≤ c)
    (ind : Independent34_128 S.e (S.e * h + p) l)
    (w : Fin 3 → Fin 4 → F[X]) (dw : ∀ i j, (w i j).natDegree ≤ 22 * c)
    (van : (∑ i, ∑ j, w i j * h ^ i.val * S.U ^ j.val * (S.e ^ 128) ^ (3 - j.val)) = 0) :
    ∀ i j, w i j = 0 := by
  have dv := allShift_128 (loc34 w S.e p h l) ((loc34_deg dw de dp).trans_lt (by omega))
    (fun x hx => loc34_zero_128 f van x (rt _ hx))
  rw [ident34 w f.high f.low] at dv
  obtain ⟨a0, b0, c0, a1, b1, c1, a2, b2, c2, a3, b3, c3⟩ :=
    kill34_128 ind _ _ _ _ _ _ _ _ _ _ _ _ dv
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

theorem uBCD76_34_128 [PerfectRing F 2] {R : Finset F} (f : Frame S 128 16384 h l p)
    (rt : Joint S R) (dh : h.natDegree = 16384)
    (ind : Independent34_128 S.e (S.e * h + p) l) :
    704 * R.card ≤ 2097152 + 203 * S.U.natDegree := by
  let c := S.U.natDegree / 128
  by_cases small : R.card ≤ 24 * c
  · unfold c at small; omega
  have top := f.top
  have de : S.e.natDegree ≤ c := by unfold c; omega
  have dp : p.natDegree ≤ c := by unfold c; omega
  have ax := f.u4e dh (by decide) c (by omega)
  obtain ⟨_, _, pu, pv⟩ := f.pack le_rfl
  let B (z : Fin 3 × Fin 4 × Fin (22 * c + 1)) : F[X] :=
    h ^ z.1.val * S.U ^ z.2.1.val * (S.e ^ 128) ^ (3 - z.2.1.val) * X ^ z.2.2.val
  have pk (z) : Packed S 2 (3 * S.ℓ) (2 * c + 22 * c) (B z) := by
    have p1 : Packed S 2 0 (2 * c) (h ^ z.1.val) := by
      have q := (ax.1.pow (2 - z.1.val)).mul (ax.2.pow z.1.val)
      have hz : z.1.val ≤ 2 := by omega
      rw [one_pow, one_mul, mul_one, mul_one, mul_zero, mul_zero, zero_add,
        ← add_mul, Nat.sub_add_cancel hz] at q
      exact q
    have p2 : Packed S 0 (3 * S.ℓ) 0 (S.U ^ z.2.1.val * (S.e ^ 128) ^ (3 - z.2.1.val)) := by
      have q := (pu.pow z.2.1.val).mul (pv.pow (3 - z.2.1.val))
      rw [mul_zero, mul_zero, zero_add, ← add_mul, show z.2.1.val + (3 - z.2.1.val) = 3 by omega,
        f.len] at q
      rw [f.len]; exact q
    simpa only [B, add_zero, zero_add, ← mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
      (c' := 2 * c + 22 * c) (by omega)
  have deg (z) : (B z).natDegree ≤ 32768 + 3 * S.U.natDegree + 22 * c := by
    have d1 : (h ^ z.1.val).natDegree ≤ 32768 := by rw [natDegree_pow, dh]; omega
    have d2 : (S.U ^ z.2.1.val * (S.e ^ 128) ^ (3 - z.2.1.val)).natDegree ≤ 3 * S.U.natDegree := by
      apply natDegree_mul_le.trans
      rw [natDegree_pow, natDegree_pow, natDegree_pow]
      apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 128 * S.e.natDegree ≤ S.U.natDegree by omega)) _).trans
      rw [← add_mul, show z.2.1.val + (3 - z.2.1.val) = 3 by omega]
    unfold B
    rw [mul_assoc (h ^ z.1.val) (S.U ^ z.2.1.val)]
    exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow]; omega))
  have good (w : Fin 3 × Fin 4 × Fin (22 * c + 1) → F) (nz : w ≠ 0) :
      (∑ z, C (w z) * B z) ≠ 0 := by
    intro hz
    let r (i : Fin 3) (j : Fin 4) : F[X] := row (fun t : Fin (22 * c + 1) => w (i, j, t))
    have van : (∑ i, ∑ j, r i j * h ^ i.val * S.U ^ j.val * (S.e ^ 128) ^ (3 - j.val)) = 0 := by
      rw [← hz, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro i _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro j _
      unfold r row
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro t _
      unfold B; ring
    have zr := clearGrid34_128 f rt c (by omega) de dp ind r (fun _ _ => row_deg _) van
    apply nz; funext ⟨i, j, t⟩
    exact row_zero (fun t : Fin (22 * c + 1) => w (i, j, t)) (zr i j) t
  have cnt : (2 * c + 22 * c + 1) * 11 < Fintype.card (Fin 3 × Fin 4 × Fin (22 * c + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; omega
  obtain ⟨Q, qn, qd, cut⟩ := interpolateWith S B 2 (3 * S.ℓ) (2 * c + 22 * c) 11 _ pk deg good
    (by rw [f.len]; decide) cnt
  have bound : Cut S ((32768 + 3 * S.U.natDegree + 22 * c) / 11) := ⟨11, by decide, Q, qn, by omega, cut⟩
  have cc := cut_card bound rt
  unfold c at cc; omega

private theorem powOrder326 (x:F) (a:F[X]) (n:ℕ) :
    (a^n).rootMultiplicity x=n*a.rootMultiplicity x:=by
  by_cases az:a=0
  ·subst a
   cases n with
   | zero => rw[pow_zero,← C_1,rootMultiplicity_C,zero_mul]
   | succ m => rw[zero_pow (Nat.succ_ne_zero m),rootMultiplicity_zero,mul_zero]
  induction n with
  | zero => rw[pow_zero,← C_1,rootMultiplicity_C,zero_mul]
  | succ n ih =>
    rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n az) az),ih,Nat.succ_mul]
private theorem sumOrder326 (x:F) {a b:F[X]} (az:a≠0) (bz:b≠0)
    (ne:a.rootMultiplicity x ≠ b.rootMultiplicity x) :
    a+b≠0 ∧ ((a+b).rootMultiplicity x=a.rootMultiplicity x ∨
    (a+b).rootMultiplicity x=b.rootMultiplicity x):=by
  have nz:a+b≠0:=by
    intro z
    have e:=eq_neg_of_add_eq_zero_left z
    rw [CharTwo.neg_eq] at e
    exact ne (congrArg (rootMultiplicity x) e)
  have h:=rootMultiplicity_add x nz
  have u:a+b+b=a:=by rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have v:a+b+a=b:=by rw[add_comm a b,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have ha:=rootMultiplicity_add (p:=a+b) (q:=b) x (by rw[u];exact az)
  have hb:=rootMultiplicity_add (p:=a+b) (q:=a) x (by rw[v];exact bz)
  rw[u] at ha
  rw[v] at hb
  exact ⟨nz,by omega⟩
private theorem range326 (x:F) {a b:F[X]} {i j:ℕ} (lt:i<j)
    (sa:(a.rootMultiplicity x)%128≤ i ∨ a=0)
    (sb:(b.rootMultiplicity x)%128=j ∨ b=0) :
    ((a+b).rootMultiplicity x)%128≤ j ∨ a+b=0:=by
  by_cases az:a=0
  ·rw[az,zero_add];exact sb.imp_left (fun h=>h.le)
  by_cases bz:b=0
  ·rw[bz,add_zero];exact sa.imp_left (fun h=>h.trans lt.le)
  have ha:=sa.resolve_right az
  have hb:=sb.resolve_right bz
  rcases (sumOrder326 x az bz (by omega)).2 with u|u <;>left <;>rw[u] <;>omega
private theorem lowOrder326 {l:F[X]} (ad:AddPoly l) (nz:l.coeff 1≠0) (x:F) :
    (l-C (l.eval x)).rootMultiplicity x=1:=by
  have tl:taylor x l=l+C (l.eval x):=by
    rw[taylor_apply,comp,ad F[X] C X (C x),eval₂_C_X]
    congr 1
    exact eval₂_at_apply C x
  have de:l.derivative.eval x≠0:=by
    rw[← taylor_coeff_one,tl,coeff_add,coeff_C,if_neg (by decide),add_zero]
    exact nz
  have d:¬(l-C (l.eval x)).derivative.IsRoot x:=by
    rw[derivative_sub,derivative_C,sub_zero];exact de
  have n:l-C (l.eval x)≠0:=by
    intro z;apply d;rw[z,derivative_zero];exact eval_zero
  have h:(l-C (l.eval x)).IsRoot x:=by rw[IsRoot,eval_sub,eval_C,sub_self]
  have lo:=(rootMultiplicity_pos n).mpr h
  have hi:¬1<(l-C (l.eval x)).rootMultiplicity x:=fun r=>d ((one_lt_rootMultiplicity_iff_isRoot n).mp r).2
  omega
private theorem triOrder326 [IsAlgClosed F] {l:F[X]} (ad:AddPoly l) (nz:l.coeff 1≠0)
    (x:F) (a b c:F[X]) :
    (a^128+b^128*l+c^128*l^2).rootMultiplicity x%128≤2:=by
  let lowZ:=l-C (l.eval x)
  have o:lowZ.rootMultiplicity x=1:=lowOrder326 ad nz x
  have zn:lowZ≠0:=by intro z;rw[z,rootMultiplicity_zero] at o;omega
  obtain ⟨u,hu⟩:=IsAlgClosed.exists_pow_nat_eq (l.eval x) (n:=128) (by decide)
  let v:=a+b*C u+c*C u^2
  have eq:a^128+b^128*l+c^128*l^2=v^128+b^128*lowZ+c^128*lowZ^2:=by
    have lz:l=lowZ+C (l.eval x):=by unfold lowZ;ring
    have pu:(C u:F[X])^128=C (l.eval x):=by rw[←map_pow,hu]
    have pv:v^128=a^128+b^128*C (l.eval x)+c^128*C (l.eval x)^2:=by
      unfold v
      rw[show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,
         mul_pow,mul_pow,pow_right_comm (C u) 2,show (2:ℕ)^7=128 by decide,pu]
    rw[pv]
    conv => lhs;rw[lz,add_pow_char _ _ 2]
    ring
  have p1:((v^128+b^128*lowZ).rootMultiplicity x)%128≤1 ∨ v^128+b^128*lowZ=0:=by
    apply range326 (i:=0) x (by decide)
    ·left;rw[powOrder326];omega
    by_cases b0:b=0
    ·right;rw[b0,zero_pow (by decide),zero_mul]
    left;rw[rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ b0) zn),powOrder326,o];omega
  have p2:((c^128*lowZ^2).rootMultiplicity x)%128=2 ∨ c^128*lowZ^2=0:=by
    by_cases c0:c=0
    ·right;rw[c0,zero_pow (by decide),zero_mul]
    left;rw[rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ c0) (pow_ne_zero _ zn)),powOrder326,powOrder326,o];omega
  rw[eq]
  rcases range326 (i:=1) (j:=2) x (by decide) p1 p2 with t|t
  ·exact t
  rw[t,rootMultiplicity_zero];decide
private theorem badOrder326 [IsAlgClosed F] {l e r:F[X]} (ad:AddPoly l)
    (nz:l.coeff 1≠0) (en:e≠0) (rn:r≠0) (x:F) (d0:r.rootMultiplicity x=0)
    (lo:3≤e.rootMultiplicity x) (hi:e.rootMultiplicity x<125)
    (nd:e.rootMultiplicity x≠63) (ne:e.rootMultiplicity x≠64)
    (a b c d f g i:F[X])
    (rel:a^128*e^2+b^128*r*e+c^128*r^2+d^128*l*e^2+f^128*l*r*e+
      g^128*l^2*e^2+i^128*l^2*r*e=0):c=0:=by
  let A:=(a^128+d^128*l+g^128*l^2)*e^2
  let B:=(b^128+f^128*l+i^128*l^2)*r*e
  have eq:A+B=c^128*r^2:=by
    have h:A+B+c^128*r^2=0:=by unfold A B;linear_combination rel
    simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left h
  by_contra cn
  have ab:A+B≠0:=by rw[eq];exact mul_ne_zero (pow_ne_zero _ cn) (pow_ne_zero _ rn)
  have co:(A+B).rootMultiplicity x%128=0:=by
    rw[eq,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ cn) (pow_ne_zero _ rn)),
      powOrder326,powOrder326,d0];omega
  have ao (an:A≠0):A.rootMultiplicity x%128≠0 ∧
      A.rootMultiplicity x= (a^128+d^128*l+g^128*l^2).rootMultiplicity x+2*e.rootMultiplicity x:=by
    have v:=triOrder326 ad nz x a d g
    unfold A at *
    rw[rootMultiplicity_mul an,powOrder326];omega
  have bo (bn:B≠0):B.rootMultiplicity x%128≠0 ∧
      B.rootMultiplicity x= (b^128+f^128*l+i^128*l^2).rootMultiplicity x+e.rootMultiplicity x:=by
    have v:=triOrder326 ad nz x b f i
    unfold B at *
    rw[rootMultiplicity_mul bn,rootMultiplicity_mul (left_ne_zero_of_mul bn),d0];omega
  by_cases az:A=0
  ·rw[az,zero_add] at co ab
   exact (bo ab).1 co
  by_cases bz:B=0
  ·rw[bz,add_zero] at co ab
   exact (ao ab).1 co
  obtain ⟨na,ha⟩:=ao az
  obtain ⟨nb,hb⟩:=bo bz
  have unequal:A.rootMultiplicity x≠B.rootMultiplicity x:=by
    have va:=triOrder326 ad nz x a d g
    have vb:=triOrder326 ad nz x b f i
    clear * - va vb ha hb lo hi
    omega
  rcases (sumOrder326 x az bz unequal).2 with h|h <;>rw[h] at co
  ·exact na co
  exact nb co
private theorem enough326 [IsAlgClosed F] {e:F[X]} {k:ℕ}
    (size:77≤e.natDegree) (lim:e.natDegree<125) (ks:k≤12*(e.natDegree+7)) :
    k<128*e.roots.toFinset.card ∨ ∃ x, 3≤e.rootMultiplicity x ∧ e.rootMultiplicity x<125 ∧
      e.rootMultiplicity x≠63 ∧ e.rootMultiplicity x≠64:=by
  by_cases ok:∃ x,3≤e.rootMultiplicity x∧e.rootMultiplicity x<125∧
      e.rootMultiplicity x≠63 ∧ e.rootMultiplicity x≠64
  ·exact .inr ok
  left
  let D:=e.roots.toFinset
  have tot:(∑ x∈D,e.rootMultiplicity x)=e.natDegree:=ubQ.ujo e D (by unfold D;exact Finset.Subset.refl _)
  have d (x:F):e.rootMultiplicity x≤64 ∧ (e.rootMultiplicity x≤2 ∨ 63≤e.rootMultiplicity x):=by
    have b:=ubQ.uj9 e {x}
    rw[Finset.sum_singleton] at b
    have t:=not_exists.mp ok x
    omega
  have total:e.natDegree≤2*D.card+62:=by
    by_cases sm:∀x∈D,e.rootMultiplicity x≤2
    ·have b:=Finset.sum_le_sum sm
     rw[tot,Finset.sum_const,smul_eq_mul] at b
     omega
    push Not at sm
    obtain ⟨x,hx,mx⟩:=sm
    have dx:=d x
    have r:∀y∈D.erase x,e.rootMultiplicity y≤2:=by
      intro y hy
      have yn:=(Finset.mem_erase.mp hy).1
      have b:=ubQ.uj9 e {y,x}
      rw[Finset.sum_insert (by simpa using yn),Finset.sum_singleton] at b
      have dy:=d y
      omega
    have b:=Finset.sum_le_sum r
    rw[Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem hx] at b
    have u:=Finset.add_sum_erase D (fun x=>e.rootMultiplicity x) hx
    rw[tot] at u
    have :=Finset.card_pos.mpr ⟨x,hx⟩
    omega
  change k<128*D.card
  omega
private theorem kill326 [IsAlgClosed F] [PerfectRing F 2]
    {e r l:F[X]} (en:e≠0) (rn:r≠0) (cop:IsCoprime r e) (ad:AddPoly l) (nz:l.coeff 1≠0)
    (size:77≤e.natDegree) (lim:e.natDegree<125)
    (a b c d f g i:F[X]) (dc:c.natDegree≤12*(e.natDegree+7))
    (van:(X+C X)^128 ∣ expand e r l a b c d f 0 g i 0):c=0:=by
  have non (x:F) (hx:0<e.rootMultiplicity x):r.eval x≠0:=by
    have ex:e.eval x=0:=(rootMultiplicity_pos en).mp hx
    intro rx
    obtain ⟨s,t,eq⟩:=cop
    have h:=congrArg (Polynomial.eval x) eq
    simp [eval_add,eval_mul,rx,ex] at h
  have pass (t:ℕ):residue 128 t c=0:=by
    have z:=uBCS_128 t van
    simp only [expand,uAkl_128,eval_add,uBCR_128] at z
    obtain ⟨aRoot,hA⟩:=uq5_128 t a
    obtain ⟨bRoot,hB⟩:=uq5_128 t b
    obtain ⟨qRoot,hQ⟩:=uq5_128 t c
    obtain ⟨dRoot,hD⟩:=uq5_128 t d
    obtain ⟨yRoot,hY⟩:=uq5_128 t f
    obtain ⟨gRoot,hG⟩:=uq5_128 t g
    obtain ⟨iRoot,hI⟩:=uq5_128 t i
    have rz:residue 128 t (0:F[X])=0:=by ext n;simp
    rw[hA,hB,hQ,hD,hY,hG,hI,rz] at z
    have rel:aRoot^128*e^2+bRoot^128*r*e+qRoot^128*r^2+dRoot^128*l*e^2+yRoot^128*l*r*e+
        gRoot^128*l^2*e^2+iRoot^128*l^2*r*e=0:=by
      apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)))
      linear_combination z
    suffices qRoot=0 by rw[hQ,this,zero_pow (by decide),mul_zero]
    rcases enough326 size lim dc with many|⟨x,lo,hi,n1,n2⟩
    ·by_contra qn
     have deg:(residue 128 t c).natDegree≤c.natDegree:=by
       apply natDegree_le_iff_coeff_eq_zero.mpr
       intro n hn
       simp [coeff_residue,coeff_eq_zero_of_natDegree_lt hn]
     rw[hQ,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ qn),natDegree_pow qRoot] at deg
     apply qn
     apply vanish_on qRoot e.roots.toFinset (by omega)
     intro x hx
     have ex:e.eval x=0:=(mem_roots en).mp (Multiset.mem_toFinset.mp hx)
     have rx:=non x ((rootMultiplicity_pos en).mpr ex)
     have h:=congrArg (Polynomial.eval x) rel
     simp [eval_add,eval_mul,eval_pow,ex,rx] at h
     exact h
    have rm:r.rootMultiplicity x=0:=rootMultiplicity_eq_zero (non x (by omega))
    exact badOrder326 ad nz en rn x rm lo hi n1 n2 aRoot bRoot qRoot dRoot yRoot gRoot iRoot rel
  ext n
  simpa using congrArg (fun p:F[X]=>p.coeff n) (pass (n%128))
private theorem loc326 {w : Fin 3 → Fin 3 → F[X]} (f : Frame S 128 16384 h l p)
    {m q:F[X]} (am:AddPoly m) (eq:S.J=m*S.e+q)
    (rel : (∑ i, ∑ j, w i j * m ^ i.val * S.U ^ j.val * (S.e ^ 128) ^ (2 - j.val)) = 0)
    (x : F) (hx : S.J.eval x = 0 ∧ S.U.eval x = 0 ∧ S.e.eval x ≠ 0) :
    X ^ 128 ∣ (loc w S.e q m l).map (evalRingHom x) := by
  let I := Ideal.span ({(X : F[X]) ^ 128} : Set F[X])
  let A := F[X] ⧸ I
  let qx : F[X] →+* A := Ideal.Quotient.mk I
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change qx _ = 0
  rcases subsingleton_or_nontrivial A with hs | ht
  · exact Subsingleton.elim _ _
  letI : Nontrivial A := ht
  let σ : F →+* A := qx.comp C
  let y := qx X
  let a := σ x
  haveI : CharP A 2 := charP_of_injective_ringHom σ.injective 2
  have nil : y ^ (2 ^ 7) = 0 := by
    unfold y; rw [← map_pow]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
  have ev (t : F[X]) : t.eval₂ σ a = σ (t.eval x) := eval₂_at_apply _ _
  have hu : IsUnit (S.e.eval₂ σ a) := by rw [ev]; exact (isUnit_iff_ne_zero.mpr hx.2.2).map σ
  have hj : S.e.eval₂ σ a * m.eval₂ σ a = q.eval₂ σ a := by
    have z : S.J.eval₂ σ a = 0 := by rw [ev, hx.1, map_zero]
    rw [eq, eval₂_add, eval₂_mul, mul_comm] at z
    simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
  have hh : S.e.eval₂ σ a * m.eval₂ σ y + q.eval₂ σ a = S.e.eval₂ σ a * m.eval₂ σ (a + y) := by
    rw [am A σ a y, ← hj, mul_add, add_comm]
  have u : S.U.eval₂ σ (a + y) = l.eval₂ σ y * (S.e.eval₂ σ a) ^ 128 := by
    have z : S.U.eval₂ σ a = 0 := by rw [ev, hx.2.1, map_zero]
    rw [f.eu, f.len, eval₂_add, eval₂_mul, eval₂_pow, eval₂_pow] at z
    rw [f.eu, f.len, eval₂_add, eval₂_mul, eval₂_pow, eval₂_pow, f.low A σ a y,
      show (128 : ℕ) = 2 ^ 7 by decide, step_pow σ a y 7 nil, step_pow σ a y 7 nil]
    linear_combination z
  have evQ : (qx.comp (mapRingHom (evalRingHom x))) = (see σ y a) := by
    ext <;> simp [see, σ, a, y]
  change (qx.comp (mapRingHom (evalRingHom x))) (loc w S.e q m l) = 0
  rw [evQ, evalLoc, hh]
  apply (hu.pow 256).mul_right_inj.mp
  rw [mul_zero]
  have vv := congrArg (eval₂RingHom σ (a + y)) rel
  simp only [map_zero, map_sum, map_mul, map_pow, coe_eval₂RingHom, u,
    show (128 : ℕ) = 2 ^ 7 by decide, step_pow σ a y 7 nil] at vv
  rw [← mul_zero ((S.e.eval₂ σ a) ^ 2), ← vv]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [mul_pow, mul_pow]
  have ri := show i.val + (2 - i.val) = 2 by omega
  have rj := show j.val + (2 - j.val) = 2 by omega
  generalize (S.e.eval₂ σ a) = v
  have i2 : v ^ i.val * v ^ (2 - i.val) = v ^ 2 := by rw [← pow_add, ri]
  have j2 : (v ^ (2 ^ 7)) ^ j.val * (v ^ (2 ^ 7)) ^ (2 - j.val) = v ^ 256 := by
    rw [← pow_add, rj, ← pow_mul]; rfl
  linear_combination (w i j).eval₂ σ (a + y) * (m.eval₂ σ (a + y)) ^ i.val * (l.eval₂ σ y) ^ j.val *
    (v ^ 256 * i2 - v ^ 2 * j2)

private theorem drop326 {w : Fin 3 → Fin 3 → F[X]} (f : Frame S 128 16384 h l p)
    {m:F[X]} (dm:m.natDegree=16384) {k:ℕ} (dw:∀ i j, (w i j).natDegree≤k)
    (kl:k<16384) (ky:16384+k<S.U.natDegree)
    (rel : (∑ i, ∑ j, w i j * m ^ i.val * S.U ^ j.val * (S.e ^ 128) ^ (2 - j.val)) = 0)
    (z0:w 2 0=0) (z1:w 2 1=0) (z2:w 2 2=0) : ∀ i j,w i j=0 := by
  have red := f.redU
  rw [f.len] at red
  have small (j : Fin 3) (dv : S.U ∣ w 0 j + w 1 j * m) : w 0 j = 0 ∧ w 1 j = 0 := by
    have d0 := dw 0 j
    have d1 := dw 1 j
    have van : w 0 j + w 1 j * m = 0 := by
      by_contra nz
      have le := (natDegree_le_of_dvd dv nz).trans (natDegree_add_le _ _)
      have lm : (w 1 j * m).natDegree ≤ k + 16384 := natDegree_mul_le.trans (by omega)
      omega
    have zb : w 1 j = 0 := by
      by_contra nb
      have nm : m ≠ 0 := by intro z; rw [z, natDegree_zero] at dm; omega
      have d := natDegree_mul nb nm
      rw [eq_neg_of_add_eq_zero_right van, natDegree_neg] at d
      omega
    exact ⟨by simpa only [zb, zero_mul, add_zero] using van, zb⟩
  have v : (w 0 0 + w 1 0 * m) * (S.e ^ 128) ^ 2 +
      ((w 0 1 + w 1 1 * m) * S.e ^ 128 + (w 0 2 + w 1 2 * m) * S.U) * S.U = 0 := by
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero,
      show (2 : ℕ) - 1 = 1 by decide, Nat.sub_self, pow_zero, pow_one, mul_one,
      z0, z1, z2, zero_mul, add_zero] at rel
    linear_combination rel
  obtain ⟨a, b⟩ := small 0 ((red.pow_right (n := 2)).dvd_of_dvd_mul_right
    (by rw [eq_neg_of_add_eq_zero_left v]; exact dvd_neg.mpr (dvd_mul_left _ _)))
  rw [a, b, zero_mul, add_zero, zero_mul, zero_add] at v
  have v1 := (mul_eq_zero.mp v).resolve_right f.un
  obtain ⟨c, d⟩ := small 1 (red.dvd_of_dvd_mul_right
    (by rw [eq_neg_of_add_eq_zero_left v1]; exact dvd_neg.mpr (dvd_mul_left _ _)))
  rw [c, d, zero_mul, add_zero, zero_mul, zero_add] at v1
  have v2 := (mul_eq_zero.mp v1).resolve_right f.un
  obtain ⟨g, i⟩ := small 2 (by rw [v2]; exact dvd_zero _)
  intro x y
  fin_cases x <;> fin_cases y <;> first
    | exact a | exact b | exact c | exact d | exact g | exact i | exact z0 | exact z1 | exact z2

private theorem clear326 [IsAlgClosed F] [PerfectRing F 2] {R:Finset F}
    (f:Frame S 128 16384 h l p) (rt:Joint S R)
    {m q:F[X]} (am:AddPoly m) (eq:S.J=m*S.e+q) (nz:l.coeff 1≠0)
    (dm:m.natDegree=16384) (dq:q.natDegree≤S.e.natDegree+7)
    (size:77≤S.e.natDegree) (lim:S.e.natDegree<118)
    (dy:S.U.natDegree=128*S.e.natDegree+8192)
    (big:14*(S.e.natDegree+7)<R.card)
    (w:Fin 3 → Fin 3 → F[X]) (dw:∀ i j,(w i j).natDegree≤12*(S.e.natDegree+7))
    (z1:w 2 1=0) (z2:w 2 2=0)
    (van:(∑ i,∑ j,w i j*m^i.val*S.U^j.val*(S.e^128)^(2-j.val))=0) :
    ∀ i j,w i j=0:=by
  have dv:=allShift_128 (loc w S.e q m l) ((loc_deg dw (by omega) dq).trans_lt (by omega))
    (fun x hx=>loc326 f am eq van x (rt x hx))
  rw[ident w am f.low,z1,z2] at dv
  simp only [zero_mul,add_zero] at dv
  have ej:S.e*m+q=S.J:=by rw[mul_comm,←eq]
  rw[ej] at dv
  have z0:=kill326 f.en f.jn f.red f.low nz size (by omega) _ _ _ _ _ _ _ (dw 2 0) dv
  exact drop326 f dm dw (by omega) (by omega) van z0 z1 z2
private def cell326 : Fin 7 → Fin 3 × Fin 3 :=
  ![(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0)]
private theorem sumSeven326 (u:Fin 7 → F[X]) :
    (∑ i,u i)=u 0+u 1+u 2+(u 3+u 4+u 5)+u 6:=by
  simp [Fin.sum_univ_succ,add_assoc]
theorem seven326 [IsAlgClosed F] [PerfectRing F 2] {R:Finset F}
    (f:Frame S 128 16384 h l p) (rt:Joint S R)
    {m q:F[X]} (am:AddPoly m) (eq:S.J=m*S.e+q) (nz:l.coeff 1≠0)
    (dm:m.natDegree=16384) (dq:q.natDegree≤S.e.natDegree+7)
    (size:77≤S.e.natDegree) (lim:S.e.natDegree<118)
    (dy:S.U.natDegree=128*S.e.natDegree+8192)
    (ax:Packed S 1 0 (S.e.natDegree+7) 1 ∧ Packed S 1 0 (S.e.natDegree+7) m) :
    192*R.card≤502400+67*S.U.natDegree:=by
  let c:=S.e.natDegree+7
  by_cases small:R.card≤14*c
  ·unfold c at small;omega
  have big:14*(S.e.natDegree+7)<R.card:=lt_of_not_ge small
  obtain ⟨_,_,pu,pv⟩:=f.pack le_rfl
  let slot (i j:Fin 3):=m^i.val*S.U^j.val*(S.e^128)^(2-j.val)
  let B (z:Fin 7 × Fin (12*c+1)):=slot (cell326 z.1).1 (cell326 z.1).2*X^z.2.val
  have pk (z:Fin 7 × Fin (12*c+1)):Packed S 2 (2*S.ℓ) (2*c+12*c) (B z):=by
    let i:=(cell326 z.1).1
    let j:=(cell326 z.1).2
    have p1:Packed S 2 0 (2*c) (m^i.val):=by
      have t:=(ax.1.pow (2-i.val)).mul (ax.2.pow i.val)
      rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,← add_mul,
        Nat.sub_add_cancel (show i.val≤2 by omega)] at t
      exact t
    have p2:Packed S 0 (2*S.ℓ) 0 (S.U^j.val*(S.e^128)^(2-j.val)):=by
      have t:=(pu.pow j.val).mul (pv.pow (2-j.val))
      rw[mul_zero,mul_zero,zero_add,← add_mul,show j.val+(2-j.val)=2 by omega,f.len] at t
      rw[f.len];exact t
    simpa only [B,slot,i,j,add_zero,zero_add,←mul_assoc] using
      ((p1.mul p2).shift z.2.val).raise (c':=2*c+12*c) (by omega)
  have deg (z:Fin 7 × Fin (12*c+1)):(B z).natDegree≤16384+2*S.U.natDegree+12*c:=by
    have d (i j:Fin 3) (cut:2*i.val+j.val≤4):
        (slot i j).natDegree≤16384+2*S.U.natDegree:=by
      refine natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans ?_)
      rw[natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,dm,dy,
        Nat.mul_add j.val]
      have hh:2-j.val+j.val=2:=by omega
      have t:=congrArg (fun a:ℕ=>a*(128*S.e.natDegree)) hh
      rw[add_mul] at t
      omega
    have cut:∀n:Fin 7,2*(cell326 n).1.val+(cell326 n).2.val≤4:=by decide
    exact natDegree_mul_le.trans (Nat.add_le_add (d _ _ (cut z.1))
       (by rw[natDegree_X_pow];omega))
  have good (w:Fin 7 × Fin (12*c+1) → F) (wn:w≠0) :
      (∑ z,C (w z)*B z)≠0:=by
    intro rel
    let a (i:Fin 7):=row (fun t:Fin (12*c+1)=>w (i,t))
    let r:Fin 3 → Fin 3 → F[X]:=![![a 0,a 1,a 2],![a 3,a 4,a 5],![a 6,0,0]]
    have dr:∀i j,(r i j).natDegree≤12*c:=by
      intro i j
      have da (n:Fin 7):(a n).natDegree≤12*c:=row_deg _
      have dz:(0:F[X]).natDegree≤12*c:=by rw[natDegree_zero];omega
      fin_cases i <;>fin_cases j
      ·exact da 0
      ·exact da 1
      ·exact da 2
      ·exact da 3
      ·exact da 4
      ·exact da 5
      ·exact da 6
      ·exact dz
      ·exact dz
    have eqv:(∑ n,a n * slot (cell326 n).1 (cell326 n).2)=0:=by
      rw[←rel,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro n _
      unfold a row
      rw[Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      unfold B
      ring
    have van:(∑ i,∑ j,r i j*m^i.val*S.U^j.val*(S.e^128)^(2-j.val))=0:=by
      rw[sumSeven326] at eqv
      simp only [Fin.sum_univ_three, mul_assoc]
      simp only [slot,mul_assoc] at eqv
      rw [show r 2 1=0 from rfl,show r 2 2=0 from rfl]
      simp only [zero_mul,add_zero]
      exact eqv
    have zr:=clear326 f rt am eq nz dm dq size lim dy big r dr rfl rfl van
    apply wn
    funext ⟨n,t⟩
    apply row_zero (fun q:Fin (12*c+1)=>w (n,q)) _ t
    fin_cases n
    ·exact zr 0 0
    ·exact zr 0 1
    ·exact zr 0 2
    ·exact zr 1 0
    ·exact zr 1 1
    ·exact zr 1 2
    ·exact zr 2 0
  have cnt:(2*c+12*c+1)*6<Fintype.card (Fin 7 × Fin (12*c+1)):=by
    simp only [Fintype.card_prod,Fintype.card_fin];omega
  obtain ⟨Q,qn,qd,cut⟩:=interpolateWith S B 2 (2*S.ℓ) (2*c+12*c) 6 _ pk deg good
    (by rw[f.len];decide) cnt
  have bound:Cut S ((16384+2*S.U.natDegree+12*c)/6):=⟨6,by decide,Q,qn,by omega,cut⟩
  have rc:=cut_card bound rt
  clear * - rc dy c
  unfold c at rc
  omega

end
end ProximityPrize.SubmissionBinaryLower.ucG.uvA
