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
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.NarrowShift62
open Polynomial B6444Field B6407SeedResidue B6445Zero
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X

private theorem rootAux256 [PerfectRing F 2] (i : ℕ) (p : F[X]) :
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

private theorem project_coeff (i : ℕ) (p : F[X][X]) (n : ℕ) :
 (project i p).coeff n = if n % 256 = i then p.coeff n else 0 := by
 rw [project,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]

private theorem project_add (i : ℕ) (p q : F[X][X]) :
 project i (p+q) = project i p + project i q := by
 ext n
 simp only [project_coeff,coeff_add]
 split_ifs <;> simp

private theorem project_C_mul (i : ℕ) (a : F[X]) (p : F[X][X]) :
 project i (C a*p) = C a*project i p := by
 ext n
 simp only [project_coeff,coeff_C_mul]
 split_ifs <;> simp

private theorem project_X_mul (i : ℕ) (p : F[X][X]) :
 project i (X^256*p) = X^256*project i p := by
 ext n
 simp only [project_coeff,coeff_X_pow_mul']
 split_ifs <;> simp <;> omega

private theorem project_zero (i : ℕ) {p : F[X][X]} (dv : (X+C X)^256 ∣ p) :
 (project i p).eval X = 0 := by
 obtain ⟨v,rfl⟩ := dv
 rw [show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,show (2:ℕ)^8=256 by decide,
  add_mul, ← map_pow,project_add,project_X_mul,project_C_mul]
 simp [CharTwo.add_self_eq_zero]

private theorem project_base (i : ℕ) (p a : F[X]) :
 (project i (C a * here p)).eval X = a * residue 256 i p := by
 have eq : project i (here p) = here (residue 256 i p) := by
  ext n
  simp only [project_coeff,here, coeff_map,coeff_residue]
  split_ifs <;>simp
 rw [project_C_mul,eq,eval_mul,eval_C,here,eval_map,eval₂_C_X]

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
  have z := project_zero t van
  simp only [expand,project_add,eval_add,project_base] at z
  obtain ⟨a',ha⟩ := rootAux256 t a
  obtain ⟨b',hb⟩ := rootAux256 t b
  obtain ⟨c',hc⟩ := rootAux256 t c
  obtain ⟨d',hd⟩ := rootAux256 t d
  obtain ⟨f',hf⟩ := rootAux256 t f
  obtain ⟨g',hg⟩ := rootAux256 t g
  obtain ⟨h',hh⟩ := rootAux256 t h
  obtain ⟨i',hi⟩ := rootAux256 t i
  obtain ⟨j',hj⟩ := rootAux256 t j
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
 (rt : Joint S R) (big : 990 < R.card) (de : S.e.natDegree ≤ 55) (dp : p.natDegree ≤ 55)
 (ind : Independent S.e (S.e*h+p) l)
 (w : Fin 3 → Fin 3 → F[X]) (dw : ∀ i j,(w i j).natDegree≤880)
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

theorem price [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
 (rt : Joint S R) (dh : h.natDegree = 8192) (lo : 8192 ≤ S.U.natDegree) (hi : S.U.natDegree ≤ 14080)
 (ind : Independent S.e (S.e*h+p) l) :
 3 * R.card ≤ 4550 + S.U.natDegree := by
 by_cases small : R.card ≤ 990
 · omega
 have top := f.top
 have de : S.e.natDegree ≤ 55 := by omega
 have dp : p.natDegree ≤ 55 := by omega
 have ax := f.hiAxis61 dh (by decide) 55 (by omega)
 obtain ⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z : Fin 3 × Fin 3 × Fin 881) : F[X] :=
   h ^ z.1.val * S.U ^ z.2.1.val * (S.e^256)^(2-z.2.1.val) * X^z.2.2.val
 have pk (z) : Packed S 2 (2*S.ℓ) (2*55+880) (B z) := by
  have p1 : Packed S 2 0 (2*55) (h^z.1.val) := by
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
    (c' := 2*55+880) (by omega)
 have deg (z) : (B z).natDegree ≤ 16384+2*S.U.natDegree+880 := by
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
 have good (w : Fin 3 × Fin 3 × Fin 881 → F) (nz : w≠0) :
  (∑ z,C (w z)*B z)≠0 := by
  intro hz
  let r (i j : Fin 3) : F[X] := row (fun t : Fin 881 => w (i,j,t))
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
  exact row_zero (fun t : Fin 881 => w (i,j,t)) (zr i j) t
 have cnt : (2*55+880+1)*8 < Fintype.card (Fin 3 × Fin 3 × Fin 881) := by
   simp only [Fintype.card_prod,Fintype.card_fin]
   decide
 obtain ⟨Q,qn,qd,cut⟩ := interpolateWith S B 2 (2*S.ℓ) (2*55+880) 8 _ pk deg good
    (by rw [f.len]; decide) cnt
 have bound : Cut S ((16384+2*S.U.natDegree+880)/8) := ⟨8,by decide,Q,qn,by omega,cut⟩
 have cc := cut_card bound rt
 omega





private def loc31 (w : Fin 4 → Fin 2 → F[X]) (e p h l : F[X]) : F[X][X] :=
 ∑ i, ∑ j, step (w i j) * (C e*here h + C p)^i.val * C e^(3-i.val) * here l^j.val

private theorem loc31_deg {w : Fin 4 → Fin 2 → F[X]} {e : F[X]} {k d : ℕ}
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

private theorem evalLoc31 {A : Type} [CommRing A] (σ : F →+* A) (x y : A)
 (w : Fin 4 → Fin 2 → F[X]) (e p h l : F[X]) :
 see σ y x (loc31 w e p h l) =
 ∑ i,∑ j,(w i j).eval₂ σ (x+y)*(e.eval₂ σ x*h.eval₂ σ y + p.eval₂ σ x)^i.val *
  (e.eval₂ σ x)^(3-i.val) * (l.eval₂ σ y)^j.val := by
 simp only [loc31,map_sum,map_mul,map_add,map_pow,see_here,see_step,see_eval,add_comm]

private theorem loc31_zero {w : Fin 4 → Fin 2 → F[X]} (f : Frame S 256 8192 h l p)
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
 rw [evalLoc31,hh]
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


def Independent31 (e r L : F[X]) : Prop :=
 ∀ a b c d f g h i : F[X],
  a^256*e^3 + b^256*r*e^2 + c^256*r^2*e + d^256*r^3 +
    f^256*L*e^3 + g^256*L*r*e^2 + h^256*L*r^2*e + i^256*L*r^3 = 0 →
  a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ f=0 ∧ g=0 ∧ h=0 ∧ i=0

private def expand31 (e r L a b c d f g h i : F[X]) : F[X][X] :=
 C (e^3)*here a + C (r*e^2)*here b + C (r^2*e)*here c + C (r^3)*here d +
 C (L*e^3)*here f + C (L*r*e^2)*here g + C (L*r^2*e)*here h + C (L*r^3)*here i

private theorem kill31 [PerfectRing F 2] {e r L : F[X]} (ind : Independent31 e r L)
 (a b c d f g h i : F[X])
 (van : (X+C X)^256 ∣ expand31 e r L a b c d f g h i) :
 a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ f=0 ∧ g=0 ∧ h=0 ∧ i=0 := by
 have pass (t : ℕ) :
   residue 256 t a = 0 ∧ residue 256 t b = 0 ∧ residue 256 t c = 0 ∧
   residue 256 t d = 0 ∧ residue 256 t f = 0 ∧ residue 256 t g = 0 ∧
   residue 256 t h = 0 ∧ residue 256 t i = 0 := by
  have z := project_zero t van
  simp only [expand31,project_add,eval_add,project_base] at z
  obtain ⟨a',ha⟩ := rootAux256 t a
  obtain ⟨b',hb⟩ := rootAux256 t b
  obtain ⟨c',hc⟩ := rootAux256 t c
  obtain ⟨d',hd⟩ := rootAux256 t d
  obtain ⟨f',hf⟩ := rootAux256 t f
  obtain ⟨g',hg⟩ := rootAux256 t g
  obtain ⟨h',hh⟩ := rootAux256 t h
  obtain ⟨i',hi⟩ := rootAux256 t i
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

private theorem ident31 {e : F[X]} (w : Fin 4 → Fin 2 → F[X]) (hh : AddPoly h) (ll : AddPoly l) :
 taylorAlgHom X (loc31 w e p h l) =
 expand31 e (e*h+p) l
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
 simp only [expand31,here,map_add,map_mul,map_pow,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_pow, cube, add_pow_char _ _ 2]
 ring_nf
 simp only [show (3 : F[X][X])=1 by linear_combination (CharTwo.two_eq_zero (R:=F[X][X])), CharTwo.two_eq_zero,mul_zero,add_zero,zero_add,mul_one]


private theorem clearGrid31 [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
 (rt : Joint S R) (big : 1320 < R.card) (de : S.e.natDegree ≤ 55) (dp : p.natDegree ≤ 55)
 (ind : Independent31 S.e (S.e*h+p) l)
 (w : Fin 4 → Fin 2 → F[X]) (dw : ∀ i j,(w i j).natDegree≤1155)
 (van : (∑ i,∑ j,w i j * h^i.val * S.U^j.val * (S.e^256)^(1-j.val)) = 0) :
 ∀ i j,w i j = 0 := by
 have dv := allShift (loc31 w S.e p h l) ((loc31_deg dw de dp).trans_lt big)
  (fun x hx => loc31_zero f van x (rt _ hx))
 rw [ident31 w f.high f.low] at dv
 obtain ⟨a,b,c,d,u,v,g,i⟩ := kill31 ind _ _ _ _ _ _ _ _ dv
 simp only [i,zero_mul,add_zero] at d v g
 simp only [i,d,v,g,zero_mul,add_zero] at b c u
 simp only [i,d,v,g,b,c,u,zero_mul,add_zero] at a
 intro s t
 fin_cases s <;> fin_cases t <;> first | exact a | exact b | exact c | exact d | exact u | exact v | exact g | exact i

theorem price31 [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
 (rt : Joint S R) (dh : h.natDegree = 8192) (lo : 12288 ≤ S.U.natDegree) (hi : S.U.natDegree ≤ 14080)
 (ind : Independent31 S.e (S.e*h+p) l) :
 3 * R.card ≤ 4550 + S.U.natDegree := by
 by_cases small : R.card ≤ 1320
 · omega
 have top := f.top
 have de : S.e.natDegree ≤ 55 := by omega
 have dp : p.natDegree ≤ 55 := by omega
 have ax := f.hiAxis61 dh (by decide) 55 (by omega)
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
  have zr := clearGrid31 f rt (by omega) de dp ind r (fun _ _ => row_deg _) van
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
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.NarrowShift62
