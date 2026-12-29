import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.ProbeAxes72
import ProximityPrize.SubmissionBinaryLower.LevelBalance71
import ProximityPrize.SubmissionBinaryLower.ZhPayFst73
import ProximityPrize.SubmissionBinaryLower.CubeLayer71
import ProximityPrize.SubmissionBinaryLower.Layer74
import ProximityPrize.SubmissionBinaryLower.Tower67
import ProximityPrize.SubmissionBinaryLower.Narrow62Eight
set_option Elab.async false
set_option linter.all false
noncomputable section
section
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
      rw [h, <- C_mul_X_pow_eq_monomial, mul_pow, <- map_pow, d, <- pow_mul, mul_left_comm, <- pow_add,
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
  add_mul, <- map_pow,uAkl,uDAP,uBCQ]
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
   rw [<- C_mul_X_pow_eq_monomial]
   simp only [here,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
     map_mul,map_pow,Bivariate.swap_C_C,Bivariate.swap_Y]
private theorem swapStep (p : F[X]) : Bivariate.swap (step p) = step p := by
 induction p using Polynomial.induction_on' with
 | add p q hp hq => simp only [step,here,Polynomial.map_add,add_comp,map_add] at *;rw [hp,hq]
 | monomial j x =>
   rw [<- C_mul_X_pow_eq_monomial]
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
    rw [<- swapCoeff, coeff_eq_zero_of_natDegree_lt hi, coeff_zero]
  · intro x hx
    have h := X_pow_dvd_iff.mp (zero x hx) j hj
    simpa using h
 simpa using _root_.map_dvd (taylorAlgHom X) u
variable {S : Source F} {p h l : F[X]}
private def loc (w : Fin 3 -> Fin 3 -> F[X]) (e p h l : F[X]) : F[X][X] :=
 ∑ i, ∑ j, step (w i j) * (C e*here h + C p)^i.val * C e^(2-i.val) * here l^j.val
private theorem loc_deg {w : Fin 3 -> Fin 3 -> F[X]} {e : F[X]} {k d : ℕ}
 (dw : ∀ i j,(w i j).natDegree <= k) (de : e.natDegree <= d) (dp : p.natDegree <= d) :
 (Bivariate.swap (loc w e p h l)).natDegree <= k+2*d := by
 simp only [loc,map_sum,map_mul,map_add,map_pow,swapStep,swapHere,Bivariate.swap_C]
 apply natDegree_sum_le_of_forall_le
 intro i _
 apply natDegree_sum_le_of_forall_le
 intro j _
 have m : (here e * C h + here p).natDegree <= d :=
  (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans
   (by rw [natDegree_C,add_zero]; exact (here_deg e).trans de)) ((here_deg p).trans dp))
 apply natDegree_mul_le.trans
 rw [natDegree_pow,natDegree_C,mul_zero,add_zero]
 apply natDegree_mul_le.trans
 rw [natDegree_pow]
 apply (Nat.add_le_add natDegree_mul_le (Nat.mul_le_mul_left _ ((here_deg e).trans de))).trans
 rw [natDegree_pow]
 apply (Nat.add_le_add_right (Nat.add_le_add ((step_deg _).trans (dw i j)) (Nat.mul_le_mul_left _ m)) _).trans
 rw [add_assoc,<-add_mul,show i.val+(2-i.val)=2 by omega]
private theorem evalLoc {A : Type} [CommRing A] (σ : F →+* A) (x y : A)
 (w : Fin 3 -> Fin 3 -> F[X]) (e p h l : F[X]) :
 see σ y x (loc w e p h l) =
 ∑ i,∑ j,(w i j).eval₂ σ (x+y)*(e.eval₂ σ x*h.eval₂ σ y + p.eval₂ σ x)^i.val *
  (e.eval₂ σ x)^(2-i.val) * (l.eval₂ σ y)^j.val := by
 simp only [loc,map_sum,map_mul,map_add,map_pow,see_here,see_step,see_eval,add_comm]
private theorem loc_zero {w : Fin 3 -> Fin 3 -> F[X]} (f : Frame S 256 8192 h l p)
 (rel : (∑ i,∑ j,w i j * h^i.val * S.U^j.val * (S.e^256)^(2-j.val)) = 0)
 (x : F) (hx : S.J.eval x=0 /\ S.U.eval x=0 /\ S.e.eval x ≠0) :
 X^256 ∣ (loc w S.e p h l).map (evalRingHom x) := by
 let I:=Ideal.span ({(X:F[X])^256}:Set F[X])
 let A:=F[X] ⧸ I
 let q : F[X] →+* A:=Ideal.Quotient.mk I
 rw [<- Ideal.mem_span_singleton,<-Ideal.Quotient.eq_zero_iff_mem]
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
  rw [<-map_pow]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have ev (t : F[X]) : t.eval₂ σ a = σ (t.eval x) := eval₂_at_apply _ _
 have hu : IsUnit (S.e.eval₂ σ a) := by rw [ev];exact (isUnit_iff_ne_zero.mpr hx.2.2).map σ
 have hj : S.e.eval₂ σ a*h.eval₂ σ a = p.eval₂ σ a := by
  have z : S.J.eval₂ σ a = 0 := by rw [ev,hx.1,map_zero]
  rw [f.ej,eval₂_add,eval₂_mul,mul_comm] at z
  simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
 have hh : S.e.eval₂ σ a*h.eval₂ σ y+p.eval₂ σ a = S.e.eval₂ σ a*h.eval₂ σ (a+y) := by
  rw [f.high A σ a y,<-hj,mul_add,add_comm]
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
 rw [<- mul_zero ((S.e.eval₂ σ a)^2),<-vv]
 simp only [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 rw [mul_pow,mul_pow]
 have ri := show i.val+(2-i.val)=2 by omega
 have rj := show j.val+(2-j.val)=2 by omega
 generalize (S.e.eval₂ σ a) = v
 have i2 : v^i.val * v^(2-i.val)=v^2 := by rw [<-pow_add,ri]
 have j2 : (v^(2^8))^j.val * (v^(2^8))^(2-j.val)=v^512 := by rw [<-pow_add,rj,<-pow_mul];rfl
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
    g^256*L*r^2 + h^256*L^2*e^2 + i^256*L^2*r*e + j^256*L^2*r^2 = 0 ->
  a=0 /\ b=0 /\ c=0 /\ d=0 /\ f=0 /\ g=0 /\ h=0 /\ i=0 /\ j=0
private def expand (e r L a b c d f g h i j : F[X]) : F[X][X] :=
 C (e^2)*here a + C (r*e)*here b + C (r^2)*here c +
 C (L*e^2)*here d + C (L*r*e)*here f + C (L*r^2)*here g +
 C (L^2*e^2)*here h + C (L^2*r*e)*here i + C (L^2*r^2)*here j
private theorem kill [PerfectRing F 2] {e r L : F[X]} (ind : Independent e r L)
 (a b c d f g h i j : F[X])
 (van : (X+C X)^256 ∣ expand e r L a b c d f g h i j) :
 a=0 /\ b=0 /\ c=0 /\ d=0 /\ f=0 /\ g=0 /\ h=0 /\ i=0 /\ j=0 := by
 have pass (t : ℕ) :
   residue 256 t a = 0 /\ residue 256 t b = 0 /\ residue 256 t c = 0 /\
   residue 256 t d = 0 /\ residue 256 t f = 0 /\ residue 256 t g = 0 /\
   residue 256 t h = 0 /\ residue 256 t i = 0 /\ residue 256 t j = 0 := by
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
private theorem ident {e : F[X]} (w : Fin 3 -> Fin 3 -> F[X]) (hh : AddPoly h) (ll : AddPoly l) :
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
 (rt : Joint S R) (big : 1044 < R.card) (de : S.e.natDegree <= 58) (dp : p.natDegree <= 58)
 (ind : Independent S.e (S.e*h+p) l)
 (w : Fin 3 -> Fin 3 -> F[X]) (dw : ∀ i j,(w i j).natDegree<=928)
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
 (rt : Joint S R) (dh : h.natDegree = 8192) (lo : 8192 <= S.U.natDegree) (hi : S.U.natDegree <= 14975)
 (ind : Independent S.e (S.e*h+p) l) :
 8 * R.card <= 17312 + 2 * S.U.natDegree := by
 by_cases small : R.card <= 1044
 · omega
 have top := f.top
 have de : S.e.natDegree <= 58 := by omega
 have dp : p.natDegree <= 58 := by omega
 have ax := f.u4e dh (by decide) 58 (by omega)
 obtain ⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z : Fin 3 × Fin 3 × Fin 929) : F[X] :=
   h ^ z.1.val * S.U ^ z.2.1.val * (S.e^256)^(2-z.2.1.val) * X^z.2.2.val
 have pk (z) : Packed S 2 (2*S.ℓ) (2*58+928) (B z) := by
  have p1 : Packed S 2 0 (2*58) (h^z.1.val) := by
   have q := (ax.1.pow (2-z.1.val)).mul (ax.2.pow z.1.val)
   have hz : z.1.val <= 2 := by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <- add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have p2 : Packed S 0 (2*S.ℓ) 0 (S.U ^ z.2.1.val * (S.e^256)^(2-z.2.1.val)) := by
   have q := (pu.pow z.2.1.val).mul (pv.pow (2-z.2.1.val))
   rw [mul_zero,mul_zero,zero_add,<-add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega,
     f.len] at q
   rw [f.len]
   exact q
  simpa only [B,add_zero,zero_add,<-mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
    (c' := 2*58+928) (by omega)
 have deg (z) : (B z).natDegree <= 16384+2*S.U.natDegree+928 := by
  have d1 : (h^z.1.val).natDegree <= 16384 := by rw [natDegree_pow,dh]; omega
  have d2 : (S.U^z.2.1.val * (S.e^256)^(2-z.2.1.val)).natDegree <= 2*S.U.natDegree := by
   apply natDegree_mul_le.trans
   rw [natDegree_pow,natDegree_pow,natDegree_pow]
   apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree <= S.U.natDegree by omega)) _).trans
   rw [<-add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega]
  unfold B
  rw [mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow];omega))
 have good (w : Fin 3 × Fin 3 × Fin 929 -> F) (nz : w≠0) :
  (∑ z,C (w z)*B z)≠0 := by
  intro hz
  let r (i j : Fin 3) : F[X] := row (fun t : Fin 929 => w (i,j,t))
  have van : (∑ i,∑ j,r i j * h^i.val * S.U^j.val * (S.e^256)^(2-j.val)) = 0 := by
   rw [<-hz, Fintype.sum_prod_type]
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
 (rt : Joint S R) (dh : h.natDegree = 8192) (lo : 8192 <= S.U.natDegree) (hi : S.U.natDegree <= 14080)
 (ind : Independent S.e (S.e*h+p) l) :
 3 * R.card <= 4550 + S.U.natDegree := by
 have step:=uBCD f rt dh lo (by omega) ind
 omega
private def loc31 (w : Fin 4 -> Fin 2 -> F[X]) (e p h l : F[X]) : F[X][X] :=
 ∑ i, ∑ j, step (w i j) * (C e*here h + C p)^i.val * C e^(3-i.val) * here l^j.val
private theorem uCTQ {w : Fin 4 -> Fin 2 -> F[X]} {e : F[X]} {k d : ℕ}
 (dw : ∀ i j,(w i j).natDegree <= k) (de : e.natDegree <= d) (dp : p.natDegree <= d) :
 (Bivariate.swap (loc31 w e p h l)).natDegree <= k+3*d := by
 simp only [loc31,map_sum,map_mul,map_add,map_pow,swapStep,swapHere,Bivariate.swap_C]
 apply natDegree_sum_le_of_forall_le
 intro i _
 apply natDegree_sum_le_of_forall_le
 intro j _
 have m : (here e * C h + here p).natDegree <= d :=
  (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans
   (by rw [natDegree_C,add_zero]; exact (here_deg e).trans de)) ((here_deg p).trans dp))
 apply natDegree_mul_le.trans
 rw [natDegree_pow,natDegree_C,mul_zero,add_zero]
 apply natDegree_mul_le.trans
 rw [natDegree_pow]
 apply (Nat.add_le_add natDegree_mul_le (Nat.mul_le_mul_left _ ((here_deg e).trans de))).trans
 rw [natDegree_pow]
 apply (Nat.add_le_add_right (Nat.add_le_add ((step_deg _).trans (dw i j)) (Nat.mul_le_mul_left _ m)) _).trans
 rw [add_assoc,<-add_mul,show i.val+(3-i.val)=3 by omega]
private theorem uCAs {A : Type} [CommRing A] (σ : F →+* A) (x y : A)
 (w : Fin 4 -> Fin 2 -> F[X]) (e p h l : F[X]) :
 see σ y x (loc31 w e p h l) =
 ∑ i,∑ j,(w i j).eval₂ σ (x+y)*(e.eval₂ σ x*h.eval₂ σ y + p.eval₂ σ x)^i.val *
  (e.eval₂ σ x)^(3-i.val) * (l.eval₂ σ y)^j.val := by
 simp only [loc31,map_sum,map_mul,map_add,map_pow,see_here,see_step,see_eval,add_comm]
private theorem uCTR {w : Fin 4 -> Fin 2 -> F[X]} (f : Frame S 256 8192 h l p)
 (rel : (∑ i,∑ j,w i j * h^i.val * S.U^j.val * (S.e^256)^(1-j.val)) = 0)
 (x : F) (hx : S.J.eval x=0 /\ S.U.eval x=0 /\ S.e.eval x ≠0) :
 X^256 ∣ (loc31 w S.e p h l).map (evalRingHom x) := by
 let I:=Ideal.span ({(X:F[X])^256}:Set F[X])
 let A:=F[X] ⧸ I
 let q : F[X] →+* A:=Ideal.Quotient.mk I
 rw [<- Ideal.mem_span_singleton,<-Ideal.Quotient.eq_zero_iff_mem]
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
  rw [<-map_pow]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have ev (t : F[X]) : t.eval₂ σ a = σ (t.eval x) := eval₂_at_apply _ _
 have hu : IsUnit (S.e.eval₂ σ a) := by rw [ev];exact (isUnit_iff_ne_zero.mpr hx.2.2).map σ
 have hj : S.e.eval₂ σ a*h.eval₂ σ a = p.eval₂ σ a := by
  have z : S.J.eval₂ σ a = 0 := by rw [ev,hx.1,map_zero]
  rw [f.ej,eval₂_add,eval₂_mul,mul_comm] at z
  simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
 have hh : S.e.eval₂ σ a*h.eval₂ σ y+p.eval₂ σ a = S.e.eval₂ σ a*h.eval₂ σ (a+y) := by
  rw [f.high A σ a y,<-hj,mul_add,add_comm]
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
 rw [<- mul_zero ((S.e.eval₂ σ a)^3),<-vv]
 simp only [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 rw [mul_pow,mul_pow]
 have ri := show i.val+(3-i.val)=3 by omega
 have rj := show j.val+(1-j.val)=1 by omega
 generalize (S.e.eval₂ σ a) = v
 have i2 : v^i.val * v^(3-i.val)=v^3 := by rw [<-pow_add,ri]
 have j2 : (v^(2^8))^j.val * (v^(2^8))^(1-j.val)=v^256 := by rw [<-pow_add,rj,<-pow_mul];rfl
 linear_combination (w i j).eval₂ σ (a+y)*(h.eval₂ σ (a+y))^i.val*(l.eval₂ σ y)^j.val *
   (v^256*i2-v^3*j2)
def u56 (e r L : F[X]) : Prop :=
 ∀ a b c d f g h i : F[X],
  a^256*e^3 + b^256*r*e^2 + c^256*r^2*e + d^256*r^3 +
    f^256*L*e^3 + g^256*L*r*e^2 + h^256*L*r^2*e + i^256*L*r^3 = 0 ->
  a=0 /\ b=0 /\ c=0 /\ d=0 /\ f=0 /\ g=0 /\ h=0 /\ i=0
private def uATM (e r L a b c d f g h i : F[X]) : F[X][X] :=
 C (e^3)*here a + C (r*e^2)*here b + C (r^2*e)*here c + C (r^3)*here d +
 C (L*e^3)*here f + C (L*r*e^2)*here g + C (L*r^2*e)*here h + C (L*r^3)*here i
private theorem kill31 [PerfectRing F 2] {e r L : F[X]} (ind : u56 e r L)
 (a b c d f g h i : F[X])
 (van : (X+C X)^256 ∣ uATM e r L a b c d f g h i) :
 a=0 /\ b=0 /\ c=0 /\ d=0 /\ f=0 /\ g=0 /\ h=0 /\ i=0 := by
 have pass (t : ℕ) :
   residue 256 t a = 0 /\ residue 256 t b = 0 /\ residue 256 t c = 0 /\
   residue 256 t d = 0 /\ residue 256 t f = 0 /\ residue 256 t g = 0 /\
   residue 256 t h = 0 /\ residue 256 t i = 0 := by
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
private theorem uCN6 {e : F[X]} (w : Fin 4 -> Fin 2 -> F[X]) (hh : AddPoly h) (ll : AddPoly l) :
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
 (rt : Joint S R) (big : 1320 < R.card) (de : S.e.natDegree <= 55) (dp : p.natDegree <= 55)
 (ind : u56 S.e (S.e*h+p) l)
 (w : Fin 4 -> Fin 2 -> F[X]) (dw : ∀ i j,(w i j).natDegree<=1155)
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
 (rt : Joint S R) (dh : h.natDegree = 8192) (lo : 12288 <= S.U.natDegree) (hi : S.U.natDegree <= 14080)
 (ind : u56 S.e (S.e*h+p) l) :
 3 * R.card <= 4550 + S.U.natDegree := by
 by_cases small : R.card <= 1320
 · omega
 have top := f.top
 have de : S.e.natDegree <= 55 := by omega
 have dp : p.natDegree <= 55 := by omega
 have ax := f.u4e dh (by decide) 55 (by omega)
 obtain ⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z : Fin 4 × Fin 2 × Fin 1156) : F[X] :=
   h ^ z.1.val * S.U ^ z.2.1.val * (S.e^256)^(1-z.2.1.val) * X^z.2.2.val
 have pk (z) : Packed S 3 (1*S.ℓ) (3*55+1155) (B z) := by
  have p1 : Packed S 3 0 (3*55) (h^z.1.val) := by
   have q := (ax.1.pow (3-z.1.val)).mul (ax.2.pow z.1.val)
   have hz : z.1.val <= 3 := by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <- add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have p2 : Packed S 0 (1*S.ℓ) 0 (S.U ^ z.2.1.val * (S.e^256)^(1-z.2.1.val)) := by
   have q := (pu.pow z.2.1.val).mul (pv.pow (1-z.2.1.val))
   rw [mul_zero,mul_zero,zero_add,<-add_mul,show z.2.1.val+(1-z.2.1.val)=1 by omega,
     f.len] at q
   rw [f.len]
   exact q
  simpa only [B,add_zero,zero_add,<-mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
    (c' := 3*55+1155) (by omega)
 have deg (z) : (B z).natDegree <= 24576+1*S.U.natDegree+1155 := by
  have d1 : (h^z.1.val).natDegree <= 24576 := by rw [natDegree_pow,dh]; omega
  have d2 : (S.U^z.2.1.val * (S.e^256)^(1-z.2.1.val)).natDegree <= 1*S.U.natDegree := by
   apply natDegree_mul_le.trans
   rw [natDegree_pow,natDegree_pow,natDegree_pow]
   apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree <= S.U.natDegree by omega)) _).trans
   rw [<-add_mul,show z.2.1.val+(1-z.2.1.val)=1 by omega]
  unfold B
  rw [mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow];omega))
 have good (w : Fin 4 × Fin 2 × Fin 1156 -> F) (nz : w≠0) :
  (∑ z,C (w z)*B z)≠0 := by
  intro hz
  let r (i : Fin 4) (j : Fin 2) : F[X] := row (fun t : Fin 1156 => w (i,j,t))
  have van : (∑ i,∑ j,r i j * h^i.val * S.U^j.val * (S.e^256)^(1-j.val)) = 0 := by
   rw [<-hz, Fintype.sum_prod_type]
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
 (rt : Joint S R) (dh : h.natDegree = 8192) (lo : 8192 <= S.U.natDegree) (hi : S.U.natDegree <= 14976)
 (ind : Independent S.e (S.e*h+p) l) :
 8 * R.card <= 17312 + 2 * S.U.natDegree := by
 by_cases small : R.card <= 1044
 · omega
 have top := f.top
 have de : S.e.natDegree <= 58 := by omega
 have dp : p.natDegree <= 58 := by omega
 have ax := f.u4e dh (by decide) 58 (by omega)
 obtain ⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z : Fin 3 × Fin 3 × Fin 929) : F[X] :=
   h ^ z.1.val * S.U ^ z.2.1.val * (S.e^256)^(2-z.2.1.val) * X^z.2.2.val
 have pk (z) : Packed S 2 (2*S.ℓ) (2*58+928) (B z) := by
  have p1 : Packed S 2 0 (2*58) (h^z.1.val) := by
   have q := (ax.1.pow (2-z.1.val)).mul (ax.2.pow z.1.val)
   have hz : z.1.val <= 2 := by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <- add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have p2 : Packed S 0 (2*S.ℓ) 0 (S.U ^ z.2.1.val * (S.e^256)^(2-z.2.1.val)) := by
   have q := (pu.pow z.2.1.val).mul (pv.pow (2-z.2.1.val))
   rw [mul_zero,mul_zero,zero_add,<-add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega,
     f.len] at q
   rw [f.len]
   exact q
  simpa only [B,add_zero,zero_add,<-mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
    (c' := 2*58+928) (by omega)
 have deg (z) : (B z).natDegree <= 16384+2*S.U.natDegree+928 := by
  have d1 : (h^z.1.val).natDegree <= 16384 := by rw [natDegree_pow,dh]; omega
  have d2 : (S.U^z.2.1.val * (S.e^256)^(2-z.2.1.val)).natDegree <= 2*S.U.natDegree := by
   apply natDegree_mul_le.trans
   rw [natDegree_pow,natDegree_pow,natDegree_pow]
   apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree <= S.U.natDegree by omega)) _).trans
   rw [<-add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega]
  unfold B
  rw [mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow];omega))
 have good (w : Fin 3 × Fin 3 × Fin 929 -> F) (nz : w≠0) :
  (∑ z,C (w z)*B z)≠0 := by
  intro hz
  let r (i j : Fin 3) : F[X] := row (fun t : Fin 929 => w (i,j,t))
  have van : (∑ i,∑ j,r i j * h^i.val * S.U^j.val * (S.e^256)^(2-j.val)) = 0 := by
   rw [<-hz, Fintype.sum_prod_type]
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
 (rt : Joint S R) (dh : h.natDegree = 8192) (lo : 8192 <= S.U.natDegree) (hi : S.U.natDegree <= 9856)
 (ind : Independent S.e (S.e*h+p) l) :
 4 * R.card <= 8496 + S.U.natDegree := by
 by_cases small : R.card <= 1044
 · omega
 have top := f.top
 have de : S.e.natDegree <= 38 := by omega
 have dp : p.natDegree <= 38 := by omega
 have ax := f.u4e dh (by decide) 38 (by omega)
 obtain ⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z : Fin 3 × Fin 3 × Fin 609) : F[X] :=
   h ^ z.1.val * S.U ^ z.2.1.val * (S.e^256)^(2-z.2.1.val) * X^z.2.2.val
 have pk (z) : Packed S 2 (2*S.ℓ) (2*38+608) (B z) := by
  have p1 : Packed S 2 0 (2*38) (h^z.1.val) := by
   have q := (ax.1.pow (2-z.1.val)).mul (ax.2.pow z.1.val)
   have hz : z.1.val <= 2 := by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <- add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have p2 : Packed S 0 (2*S.ℓ) 0 (S.U ^ z.2.1.val * (S.e^256)^(2-z.2.1.val)) := by
   have q := (pu.pow z.2.1.val).mul (pv.pow (2-z.2.1.val))
   rw [mul_zero,mul_zero,zero_add,<-add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega,
     f.len] at q
   rw [f.len]
   exact q
  simpa only [B,add_zero,zero_add,<-mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
    (c' := 2*38+608) (by omega)
 have deg (z) : (B z).natDegree <= 16384+2*S.U.natDegree+608 := by
  have d1 : (h^z.1.val).natDegree <= 16384 := by rw [natDegree_pow,dh]; omega
  have d2 : (S.U^z.2.1.val * (S.e^256)^(2-z.2.1.val)).natDegree <= 2*S.U.natDegree := by
   apply natDegree_mul_le.trans
   rw [natDegree_pow,natDegree_pow,natDegree_pow]
   apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree <= S.U.natDegree by omega)) _).trans
   rw [<-add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega]
  unfold B
  rw [mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow];omega))
 have good (w : Fin 3 × Fin 3 × Fin 609 -> F) (nz : w≠0) :
  (∑ z,C (w z)*B z)≠0 := by
  intro hz
  let r (i j : Fin 3) : F[X] := row (fun t : Fin 609 => w (i,j,t))
  have van : (∑ i,∑ j,r i j * h^i.val * S.U^j.val * (S.e^256)^(2-j.val)) = 0 := by
   rw [<-hz, Fintype.sum_prod_type]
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
 (rt : Joint S R) (dh : h.natDegree = 8192) (lo : 12288 <= S.U.natDegree) (hi : S.U.natDegree <= 14080)
 (ind : u56 S.e (S.e*h+p) l) :
 7 * R.card <= 25731 + S.U.natDegree := by
 by_cases small : R.card <= 1320
 · omega
 have top := f.top
 have de : S.e.natDegree <= 55 := by omega
 have dp : p.natDegree <= 55 := by omega
 have ax := f.u4e dh (by decide) 55 (by omega)
 obtain ⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z : Fin 4 × Fin 2 × Fin 1156) : F[X] :=
   h ^ z.1.val * S.U ^ z.2.1.val * (S.e^256)^(1-z.2.1.val) * X^z.2.2.val
 have pk (z) : Packed S 3 (1*S.ℓ) (3*55+1155) (B z) := by
  have p1 : Packed S 3 0 (3*55) (h^z.1.val) := by
   have q := (ax.1.pow (3-z.1.val)).mul (ax.2.pow z.1.val)
   have hz : z.1.val <= 3 := by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <- add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have p2 : Packed S 0 (1*S.ℓ) 0 (S.U ^ z.2.1.val * (S.e^256)^(1-z.2.1.val)) := by
   have q := (pu.pow z.2.1.val).mul (pv.pow (1-z.2.1.val))
   rw [mul_zero,mul_zero,zero_add,<-add_mul,show z.2.1.val+(1-z.2.1.val)=1 by omega,
     f.len] at q
   rw [f.len]
   exact q
  simpa only [B,add_zero,zero_add,<-mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
    (c' := 3*55+1155) (by omega)
 have deg (z) : (B z).natDegree <= 24576+1*S.U.natDegree+1155 := by
  have d1 : (h^z.1.val).natDegree <= 24576 := by rw [natDegree_pow,dh]; omega
  have d2 : (S.U^z.2.1.val * (S.e^256)^(1-z.2.1.val)).natDegree <= 1*S.U.natDegree := by
   apply natDegree_mul_le.trans
   rw [natDegree_pow,natDegree_pow,natDegree_pow]
   apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree <= S.U.natDegree by omega)) _).trans
   rw [<-add_mul,show z.2.1.val+(1-z.2.1.val)=1 by omega]
  unfold B
  rw [mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow];omega))
 have good (w : Fin 4 × Fin 2 × Fin 1156 -> F) (nz : w≠0) :
  (∑ z,C (w z)*B z)≠0 := by
  intro hz
  let r (i : Fin 4) (j : Fin 2) : F[X] := row (fun t : Fin 1156 => w (i,j,t))
  have van : (∑ i,∑ j,r i j * h^i.val * S.U^j.val * (S.e^256)^(1-j.val)) = 0 := by
   rw [<-hz, Fintype.sum_prod_type]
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
 (rt : Joint S R) (c : ℕ) (big : 18*c < R.card) (de : S.e.natDegree <= c) (dp : p.natDegree <= c)
 (ind : Independent S.e (S.e*h+p) l)
 (w : Fin 3 -> Fin 3 -> F[X]) (dw : ∀ i j,(w i j).natDegree <= 16*c)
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
 128 * R.card <= 262144 + 33 * S.U.natDegree := by
 let c := S.U.natDegree / 256
 by_cases small : R.card <= 18*c
 · unfold c at small; omega
 have top := f.top
 have de : S.e.natDegree <= c := by unfold c; omega
 have dp : p.natDegree <= c := by unfold c; omega
 have ax := f.u4e dh (by decide) c (by omega)
 obtain ⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z : Fin 3 × Fin 3 × Fin (16*c+1)) : F[X] :=
   h ^ z.1.val * S.U ^ z.2.1.val * (S.e^256)^(2-z.2.1.val) * X^z.2.2.val
 have pk (z) : Packed S 2 (2*S.ℓ) (2*c+16*c) (B z) := by
  have p1 : Packed S 2 0 (2*c) (h^z.1.val) := by
   have q := (ax.1.pow (2-z.1.val)).mul (ax.2.pow z.1.val)
   have hz : z.1.val <= 2 := by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <- add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have p2 : Packed S 0 (2*S.ℓ) 0 (S.U ^ z.2.1.val * (S.e^256)^(2-z.2.1.val)) := by
   have q := (pu.pow z.2.1.val).mul (pv.pow (2-z.2.1.val))
   rw [mul_zero,mul_zero,zero_add,<-add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega,
     f.len] at q
   rw [f.len]
   exact q
  simpa only [B,add_zero,zero_add,<-mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
    (c' := 2*c+16*c) (by omega)
 have deg (z) : (B z).natDegree <= 16384+2*S.U.natDegree+16*c := by
  have d1 : (h^z.1.val).natDegree <= 16384 := by rw [natDegree_pow,dh]; omega
  have d2 : (S.U^z.2.1.val * (S.e^256)^(2-z.2.1.val)).natDegree <= 2*S.U.natDegree := by
   apply natDegree_mul_le.trans
   rw [natDegree_pow,natDegree_pow,natDegree_pow]
   apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree <= S.U.natDegree by omega)) _).trans
   rw [<-add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega]
  unfold B
  rw [mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow];omega))
 have good (w : Fin 3 × Fin 3 × Fin (16*c+1) -> F) (nz : w≠0) :
  (∑ z,C (w z)*B z)≠0 := by
  intro hz
  let r (i j : Fin 3) : F[X] := row (fun t : Fin (16*c+1) => w (i,j,t))
  have van : (∑ i,∑ j,r i j * h^i.val * S.U^j.val * (S.e^256)^(2-j.val)) = 0 := by
   rw [<-hz, Fintype.sum_prod_type]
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
 (rt : Joint S R) (c : ℕ) (big : 24*c < R.card) (de : S.e.natDegree <= c) (dp : p.natDegree <= c)
 (ind : u56 S.e (S.e*h+p) l)
 (w : Fin 4 -> Fin 2 -> F[X]) (dw : ∀ i j,(w i j).natDegree <= 21*c)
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
 1792 * R.card <= 6291456 + 277 * S.U.natDegree := by
 let c := S.U.natDegree / 256
 by_cases small : R.card <= 24*c
 · unfold c at small; omega
 have top := f.top
 have de : S.e.natDegree <= c := by unfold c; omega
 have dp : p.natDegree <= c := by unfold c; omega
 have ax := f.u4e dh (by decide) c (by omega)
 obtain ⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z : Fin 4 × Fin 2 × Fin (21*c+1)) : F[X] :=
   h ^ z.1.val * S.U ^ z.2.1.val * (S.e^256)^(1-z.2.1.val) * X^z.2.2.val
 have pk (z) : Packed S 3 (1*S.ℓ) (3*c+21*c) (B z) := by
  have p1 : Packed S 3 0 (3*c) (h^z.1.val) := by
   have q := (ax.1.pow (3-z.1.val)).mul (ax.2.pow z.1.val)
   have hz : z.1.val <= 3 := by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <- add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have p2 : Packed S 0 (1*S.ℓ) 0 (S.U ^ z.2.1.val * (S.e^256)^(1-z.2.1.val)) := by
   have q := (pu.pow z.2.1.val).mul (pv.pow (1-z.2.1.val))
   rw [mul_zero,mul_zero,zero_add,<-add_mul,show z.2.1.val+(1-z.2.1.val)=1 by omega,
     f.len] at q
   rw [f.len]
   exact q
  simpa only [B,add_zero,zero_add,<-mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
    (c' := 3*c+21*c) (by omega)
 have deg (z) : (B z).natDegree <= 24576+1*S.U.natDegree+21*c := by
  have d1 : (h^z.1.val).natDegree <= 24576 := by rw [natDegree_pow,dh]; omega
  have d2 : (S.U^z.2.1.val * (S.e^256)^(1-z.2.1.val)).natDegree <= 1*S.U.natDegree := by
   apply natDegree_mul_le.trans
   rw [natDegree_pow,natDegree_pow,natDegree_pow]
   apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree <= S.U.natDegree by omega)) _).trans
   rw [<-add_mul,show z.2.1.val+(1-z.2.1.val)=1 by omega]
  unfold B
  rw [mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow];omega))
 have good (w : Fin 4 × Fin 2 × Fin (21*c+1) -> F) (nz : w≠0) :
  (∑ z,C (w z)*B z)≠0 := by
  intro hz
  let r (i : Fin 4) (j : Fin 2) : F[X] := row (fun t : Fin (21*c+1) => w (i,j,t))
  have van : (∑ i,∑ j,r i j * h^i.val * S.U^j.val * (S.e^256)^(1-j.val)) = 0 := by
   rw [<-hz, Fintype.sum_prod_type]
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
      rw [h, <- C_mul_X_pow_eq_monomial, mul_pow, <- map_pow, d, <- pow_mul, mul_left_comm, <- pow_add,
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
    add_mul, <- map_pow, uAkl_128, uDAP_128, uBCQ_128]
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
      rw [<- swapCoeff, coeff_eq_zero_of_natDegree_lt hi, coeff_zero]
    · intro x hx
      have h := X_pow_dvd_iff.mp (zero x hx) j hj
      simpa using h
  simpa using _root_.map_dvd (taylorAlgHom X) u
private theorem loc_zero_128 {w : Fin 3 -> Fin 3 -> F[X]} (f : Frame S 128 16384 h l p)
    (rel : (∑ i, ∑ j, w i j * h ^ i.val * S.U ^ j.val * (S.e ^ 128) ^ (2 - j.val)) = 0)
    (x : F) (hx : S.J.eval x = 0 /\ S.U.eval x = 0 /\ S.e.eval x ≠ 0) :
    X ^ 128 ∣ (loc w S.e p h l).map (evalRingHom x) := by
  let I := Ideal.span ({(X : F[X]) ^ 128} : Set F[X])
  let A := F[X] ⧸ I
  let q : F[X] →+* A := Ideal.Quotient.mk I
  rw [<- Ideal.mem_span_singleton, <- Ideal.Quotient.eq_zero_iff_mem]
  change q _ = 0
  rcases subsingleton_or_nontrivial A with hs | ht
  · exact Subsingleton.elim _ _
  letI : Nontrivial A := ht
  let σ : F →+* A := q.comp C
  let y := q X
  let a := σ x
  haveI : CharP A 2 := charP_of_injective_ringHom σ.injective 2
  have nil : y ^ (2 ^ 7) = 0 := by
    unfold y; rw [<- map_pow]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
  have ev (t : F[X]) : t.eval₂ σ a = σ (t.eval x) := eval₂_at_apply _ _
  have hu : IsUnit (S.e.eval₂ σ a) := by rw [ev]; exact (isUnit_iff_ne_zero.mpr hx.2.2).map σ
  have hj : S.e.eval₂ σ a * h.eval₂ σ a = p.eval₂ σ a := by
    have z : S.J.eval₂ σ a = 0 := by rw [ev, hx.1, map_zero]
    rw [f.ej, eval₂_add, eval₂_mul, mul_comm] at z
    simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
  have hh : S.e.eval₂ σ a * h.eval₂ σ y + p.eval₂ σ a = S.e.eval₂ σ a * h.eval₂ σ (a + y) := by
    rw [f.high A σ a y, <- hj, mul_add, add_comm]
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
  rw [<- mul_zero ((S.e.eval₂ σ a) ^ 2), <- vv]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [mul_pow, mul_pow]
  have ri := show i.val + (2 - i.val) = 2 by omega
  have rj := show j.val + (2 - j.val) = 2 by omega
  generalize (S.e.eval₂ σ a) = v
  have i2 : v ^ i.val * v ^ (2 - i.val) = v ^ 2 := by rw [<- pow_add, ri]
  have j2 : (v ^ (2 ^ 7)) ^ j.val * (v ^ (2 ^ 7)) ^ (2 - j.val) = v ^ 256 := by
    rw [<- pow_add, rj, <- pow_mul]; rfl
  linear_combination (w i j).eval₂ σ (a + y) * (h.eval₂ σ (a + y)) ^ i.val * (l.eval₂ σ y) ^ j.val *
    (v ^ 256 * i2 - v ^ 2 * j2)
def Independent128 (e r L : F[X]) : Prop :=
  ∀ a b c d f g h i j : F[X],
    a ^ 128 * e ^ 2 + b ^ 128 * r * e + c ^ 128 * r ^ 2 + d ^ 128 * L * e ^ 2 + f ^ 128 * L * r * e +
      g ^ 128 * L * r ^ 2 + h ^ 128 * L ^ 2 * e ^ 2 + i ^ 128 * L ^ 2 * r * e + j ^ 128 * L ^ 2 * r ^ 2 = 0 ->
    a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ f = 0 /\ g = 0 /\ h = 0 /\ i = 0 /\ j = 0
private theorem kill_128 [PerfectRing F 2] {e r L : F[X]} (ind : Independent128 e r L)
    (a b c d f g h i j : F[X])
    (van : (X + C X) ^ 128 ∣ expand e r L a b c d f g h i j) :
    a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ f = 0 /\ g = 0 /\ h = 0 /\ i = 0 /\ j = 0 := by
  have pass (t : ℕ) :
      residue 128 t a = 0 /\ residue 128 t b = 0 /\ residue 128 t c = 0 /\
      residue 128 t d = 0 /\ residue 128 t f = 0 /\ residue 128 t g = 0 /\
      residue 128 t h = 0 /\ residue 128 t i = 0 /\ residue 128 t j = 0 := by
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
    (rt : Joint S R) (c : ℕ) (big : 18 * c < R.card) (de : S.e.natDegree <= c) (dp : p.natDegree <= c)
    (ind : Independent128 S.e (S.e * h + p) l)
    (w : Fin 3 -> Fin 3 -> F[X]) (dw : ∀ i j, (w i j).natDegree <= 16 * c)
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
    64 * R.card <= 262144 + 17 * S.U.natDegree := by
  let c := S.U.natDegree / 128
  by_cases small : R.card <= 18 * c
  · unfold c at small; omega
  have top := f.top
  have de : S.e.natDegree <= c := by unfold c; omega
  have dp : p.natDegree <= c := by unfold c; omega
  have ax := f.u4e dh (by decide) c (by omega)
  obtain ⟨_, _, pu, pv⟩ := f.pack le_rfl
  let B (z : Fin 3 × Fin 3 × Fin (16 * c + 1)) : F[X] :=
    h ^ z.1.val * S.U ^ z.2.1.val * (S.e ^ 128) ^ (2 - z.2.1.val) * X ^ z.2.2.val
  have pk (z) : Packed S 2 (2 * S.ℓ) (2 * c + 16 * c) (B z) := by
    have p1 : Packed S 2 0 (2 * c) (h ^ z.1.val) := by
      have q := (ax.1.pow (2 - z.1.val)).mul (ax.2.pow z.1.val)
      have hz : z.1.val <= 2 := by omega
      rw [one_pow, one_mul, mul_one, mul_one, mul_zero, mul_zero, zero_add,
        <- add_mul, Nat.sub_add_cancel hz] at q
      exact q
    have p2 : Packed S 0 (2 * S.ℓ) 0 (S.U ^ z.2.1.val * (S.e ^ 128) ^ (2 - z.2.1.val)) := by
      have q := (pu.pow z.2.1.val).mul (pv.pow (2 - z.2.1.val))
      rw [mul_zero, mul_zero, zero_add, <- add_mul, show z.2.1.val + (2 - z.2.1.val) = 2 by omega,
        f.len] at q
      rw [f.len]; exact q
    simpa only [B, add_zero, zero_add, <- mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
      (c' := 2 * c + 16 * c) (by omega)
  have deg (z) : (B z).natDegree <= 32768 + 2 * S.U.natDegree + 16 * c := by
    have d1 : (h ^ z.1.val).natDegree <= 32768 := by rw [natDegree_pow, dh]; omega
    have d2 : (S.U ^ z.2.1.val * (S.e ^ 128) ^ (2 - z.2.1.val)).natDegree <= 2 * S.U.natDegree := by
      apply natDegree_mul_le.trans
      rw [natDegree_pow, natDegree_pow, natDegree_pow]
      apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 128 * S.e.natDegree <= S.U.natDegree by omega)) _).trans
      rw [<- add_mul, show z.2.1.val + (2 - z.2.1.val) = 2 by omega]
    unfold B
    rw [mul_assoc (h ^ z.1.val) (S.U ^ z.2.1.val)]
    exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow]; omega))
  have good (w : Fin 3 × Fin 3 × Fin (16 * c + 1) -> F) (nz : w ≠ 0) :
      (∑ z, C (w z) * B z) ≠ 0 := by
    intro hz
    let r (i j : Fin 3) : F[X] := row (fun t : Fin (16 * c + 1) => w (i, j, t))
    have van : (∑ i, ∑ j, r i j * h ^ i.val * S.U ^ j.val * (S.e ^ 128) ^ (2 - j.val)) = 0 := by
      rw [<- hz, Fintype.sum_prod_type]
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
private theorem uCTR_128 {w : Fin 4 -> Fin 2 -> F[X]} (f : Frame S 128 16384 h l p)
    (rel : (∑ i, ∑ j, w i j * h ^ i.val * S.U ^ j.val * (S.e ^ 128) ^ (1 - j.val)) = 0)
    (x : F) (hx : S.J.eval x = 0 /\ S.U.eval x = 0 /\ S.e.eval x ≠ 0) :
    X ^ 128 ∣ (loc31 w S.e p h l).map (evalRingHom x) := by
  let I := Ideal.span ({(X : F[X]) ^ 128} : Set F[X])
  let A := F[X] ⧸ I
  let q : F[X] →+* A := Ideal.Quotient.mk I
  rw [<- Ideal.mem_span_singleton, <- Ideal.Quotient.eq_zero_iff_mem]
  change q _ = 0
  rcases subsingleton_or_nontrivial A with hs | ht
  · exact Subsingleton.elim _ _
  letI : Nontrivial A := ht
  let σ : F →+* A := q.comp C
  let y := q X
  let a := σ x
  haveI : CharP A 2 := charP_of_injective_ringHom σ.injective 2
  have nil : y ^ (2 ^ 7) = 0 := by
    unfold y; rw [<- map_pow]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
  have ev (t : F[X]) : t.eval₂ σ a = σ (t.eval x) := eval₂_at_apply _ _
  have hu : IsUnit (S.e.eval₂ σ a) := by rw [ev]; exact (isUnit_iff_ne_zero.mpr hx.2.2).map σ
  have hj : S.e.eval₂ σ a * h.eval₂ σ a = p.eval₂ σ a := by
    have z : S.J.eval₂ σ a = 0 := by rw [ev, hx.1, map_zero]
    rw [f.ej, eval₂_add, eval₂_mul, mul_comm] at z
    simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
  have hh : S.e.eval₂ σ a * h.eval₂ σ y + p.eval₂ σ a = S.e.eval₂ σ a * h.eval₂ σ (a + y) := by
    rw [f.high A σ a y, <- hj, mul_add, add_comm]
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
  rw [<- mul_zero ((S.e.eval₂ σ a) ^ 3), <- vv]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [mul_pow, mul_pow]
  have ri := show i.val + (3 - i.val) = 3 by omega
  have rj := show j.val + (1 - j.val) = 1 by omega
  generalize (S.e.eval₂ σ a) = v
  have i2 : v ^ i.val * v ^ (3 - i.val) = v ^ 3 := by rw [<- pow_add, ri]
  have j2 : (v ^ (2 ^ 7)) ^ j.val * (v ^ (2 ^ 7)) ^ (1 - j.val) = v ^ 128 := by
    rw [<- pow_add, rj, <- pow_mul]; rfl
  linear_combination (w i j).eval₂ σ (a + y) * (h.eval₂ σ (a + y)) ^ i.val * (l.eval₂ σ y) ^ j.val *
    (v ^ 128 * i2 - v ^ 3 * j2)
def u56_128 (e r L : F[X]) : Prop :=
  ∀ a b c d f g h i : F[X],
    a ^ 128 * e ^ 3 + b ^ 128 * r * e ^ 2 + c ^ 128 * r ^ 2 * e + d ^ 128 * r ^ 3 +
      f ^ 128 * L * e ^ 3 + g ^ 128 * L * r * e ^ 2 + h ^ 128 * L * r ^ 2 * e + i ^ 128 * L * r ^ 3 = 0 ->
    a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ f = 0 /\ g = 0 /\ h = 0 /\ i = 0
private theorem kill31_128 [PerfectRing F 2] {e r L : F[X]} (ind : u56_128 e r L)
    (a b c d f g h i : F[X])
    (van : (X + C X) ^ 128 ∣ uATM e r L a b c d f g h i) :
    a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ f = 0 /\ g = 0 /\ h = 0 /\ i = 0 := by
  have pass (t : ℕ) :
      residue 128 t a = 0 /\ residue 128 t b = 0 /\ residue 128 t c = 0 /\
      residue 128 t d = 0 /\ residue 128 t f = 0 /\ residue 128 t g = 0 /\
      residue 128 t h = 0 /\ residue 128 t i = 0 := by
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
    (rt : Joint S R) (c : ℕ) (big : 24 * c < R.card) (de : S.e.natDegree <= c) (dp : p.natDegree <= c)
    (ind : u56_128 S.e (S.e * h + p) l)
    (w : Fin 4 -> Fin 2 -> F[X]) (dw : ∀ i j, (w i j).natDegree <= 21 * c)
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
    (rt : Joint S R) (dh : h.natDegree = 16384) (hi : S.U.natDegree <= 32768)
    (ind : u56_128 S.e (S.e * h + p) l) :
    896 * R.card <= 6291456 + 149 * S.U.natDegree := by
  let c := S.U.natDegree / 128
  by_cases small : R.card <= 24 * c
  · unfold c at small; omega
  have top := f.top
  have de : S.e.natDegree <= c := by unfold c; omega
  have dp : p.natDegree <= c := by unfold c; omega
  have ax := f.u4e dh (by decide) c (by omega)
  obtain ⟨_, _, pu, pv⟩ := f.pack le_rfl
  let B (z : Fin 4 × Fin 2 × Fin (21 * c + 1)) : F[X] :=
    h ^ z.1.val * S.U ^ z.2.1.val * (S.e ^ 128) ^ (1 - z.2.1.val) * X ^ z.2.2.val
  have pk (z) : Packed S 3 (1 * S.ℓ) (3 * c + 21 * c) (B z) := by
    have p1 : Packed S 3 0 (3 * c) (h ^ z.1.val) := by
      have q := (ax.1.pow (3 - z.1.val)).mul (ax.2.pow z.1.val)
      have hz : z.1.val <= 3 := by omega
      rw [one_pow, one_mul, mul_one, mul_one, mul_zero, mul_zero, zero_add,
        <- add_mul, Nat.sub_add_cancel hz] at q
      exact q
    have p2 : Packed S 0 (1 * S.ℓ) 0 (S.U ^ z.2.1.val * (S.e ^ 128) ^ (1 - z.2.1.val)) := by
      have q := (pu.pow z.2.1.val).mul (pv.pow (1 - z.2.1.val))
      rw [mul_zero, mul_zero, zero_add, <- add_mul, show z.2.1.val + (1 - z.2.1.val) = 1 by omega,
        f.len] at q
      rw [f.len]; exact q
    simpa only [B, add_zero, zero_add, <- mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
      (c' := 3 * c + 21 * c) (by omega)
  have deg (z) : (B z).natDegree <= 49152 + 1 * S.U.natDegree + 21 * c := by
    have d1 : (h ^ z.1.val).natDegree <= 49152 := by rw [natDegree_pow, dh]; omega
    have d2 : (S.U ^ z.2.1.val * (S.e ^ 128) ^ (1 - z.2.1.val)).natDegree <= 1 * S.U.natDegree := by
      apply natDegree_mul_le.trans
      rw [natDegree_pow, natDegree_pow, natDegree_pow]
      apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 128 * S.e.natDegree <= S.U.natDegree by omega)) _).trans
      rw [<- add_mul, show z.2.1.val + (1 - z.2.1.val) = 1 by omega]
    unfold B
    rw [mul_assoc (h ^ z.1.val) (S.U ^ z.2.1.val)]
    exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow]; omega))
  have good (w : Fin 4 × Fin 2 × Fin (21 * c + 1) -> F) (nz : w ≠ 0) :
      (∑ z, C (w z) * B z) ≠ 0 := by
    intro hz
    let r (i : Fin 4) (j : Fin 2) : F[X] := row (fun t : Fin (21 * c + 1) => w (i, j, t))
    have van : (∑ i, ∑ j, r i j * h ^ i.val * S.U ^ j.val * (S.e ^ 128) ^ (1 - j.val)) = 0 := by
      rw [<- hz, Fintype.sum_prod_type]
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
private def loc34 (w : Fin 3 -> Fin 4 -> F[X]) (e p h l : F[X]) : F[X][X] :=
  ∑ i, ∑ j, step (w i j) * (C e * here h + C p) ^ i.val * C e ^ (2 - i.val) * here l ^ j.val
private theorem loc34_deg {w : Fin 3 -> Fin 4 -> F[X]} {e : F[X]} {k d : ℕ}
    (dw : ∀ i j, (w i j).natDegree <= k) (de : e.natDegree <= d) (dp : p.natDegree <= d) :
    (Bivariate.swap (loc34 w e p h l)).natDegree <= k + 2 * d := by
  simp only [loc34, map_sum, map_mul, map_add, map_pow, swapStep, swapHere, Bivariate.swap_C]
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
  rw [add_assoc, <- add_mul, show i.val + (2 - i.val) = 2 by omega]
private theorem evalLoc34 {A : Type} [CommRing A] (σ : F →+* A) (x y : A)
    (w : Fin 3 -> Fin 4 -> F[X]) (e p h l : F[X]) :
    see σ y x (loc34 w e p h l) =
    ∑ i, ∑ j, (w i j).eval₂ σ (x + y) * (e.eval₂ σ x * h.eval₂ σ y + p.eval₂ σ x) ^ i.val *
      (e.eval₂ σ x) ^ (2 - i.val) * (l.eval₂ σ y) ^ j.val := by
  simp only [loc34, map_sum, map_mul, map_add, map_pow, see_here, see_step, see_eval, add_comm]
private theorem loc34_zero {w : Fin 3 -> Fin 4 -> F[X]} (f : Frame S 256 8192 h l p)
    (rel : (∑ i, ∑ j, w i j * h ^ i.val * S.U ^ j.val * (S.e ^ 256) ^ (3 - j.val)) = 0)
    (x : F) (hx : S.J.eval x = 0 /\ S.U.eval x = 0 /\ S.e.eval x ≠ 0) :
    X ^ 256 ∣ (loc34 w S.e p h l).map (evalRingHom x) := by
  let I := Ideal.span ({(X : F[X]) ^ 256} : Set F[X])
  let A := F[X] ⧸ I
  let q : F[X] →+* A := Ideal.Quotient.mk I
  rw [<- Ideal.mem_span_singleton, <- Ideal.Quotient.eq_zero_iff_mem]
  change q _ = 0
  rcases subsingleton_or_nontrivial A with hs | ht
  · exact Subsingleton.elim _ _
  letI : Nontrivial A := ht
  let σ : F →+* A := q.comp C
  let y := q X
  let a := σ x
  haveI : CharP A 2 := charP_of_injective_ringHom σ.injective 2
  have nil : y ^ (2 ^ 8) = 0 := by
    unfold y; rw [<- map_pow]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
  have ev (t : F[X]) : t.eval₂ σ a = σ (t.eval x) := eval₂_at_apply _ _
  have hu : IsUnit (S.e.eval₂ σ a) := by rw [ev]; exact (isUnit_iff_ne_zero.mpr hx.2.2).map σ
  have hj : S.e.eval₂ σ a * h.eval₂ σ a = p.eval₂ σ a := by
    have z : S.J.eval₂ σ a = 0 := by rw [ev, hx.1, map_zero]
    rw [f.ej, eval₂_add, eval₂_mul, mul_comm] at z
    simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
  have hh : S.e.eval₂ σ a * h.eval₂ σ y + p.eval₂ σ a = S.e.eval₂ σ a * h.eval₂ σ (a + y) := by
    rw [f.high A σ a y, <- hj, mul_add, add_comm]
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
  rw [<- mul_zero ((S.e.eval₂ σ a) ^ 2), <- vv]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [mul_pow, mul_pow]
  have ri := show i.val + (2 - i.val) = 2 by omega
  have rj := show j.val + (3 - j.val) = 3 by omega
  generalize (S.e.eval₂ σ a) = v
  have i2 : v ^ i.val * v ^ (2 - i.val) = v ^ 2 := by rw [<- pow_add, ri]
  have j2 : (v ^ (2 ^ 8)) ^ j.val * (v ^ (2 ^ 8)) ^ (3 - j.val) = v ^ 768 := by
    rw [<- pow_add, rj, <- pow_mul]; rfl
  linear_combination (w i j).eval₂ σ (a + y) * (h.eval₂ σ (a + y)) ^ i.val * (l.eval₂ σ y) ^ j.val *
    (v ^ 768 * i2 - v ^ 2 * j2)
def Independent34 (e r L : F[X]) : Prop :=
  ∀ a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : F[X],
    a₀ ^ 256 * e ^ 2 + b₀ ^ 256 * r * e + c₀ ^ 256 * r ^ 2 +
    a₁ ^ 256 * L * e ^ 2 + b₁ ^ 256 * L * r * e + c₁ ^ 256 * L * r ^ 2 +
    a₂ ^ 256 * L ^ 2 * e ^ 2 + b₂ ^ 256 * L ^ 2 * r * e + c₂ ^ 256 * L ^ 2 * r ^ 2 +
    a₃ ^ 256 * L ^ 3 * e ^ 2 + b₃ ^ 256 * L ^ 3 * r * e + c₃ ^ 256 * L ^ 3 * r ^ 2 = 0 ->
    a₀ = 0 /\ b₀ = 0 /\ c₀ = 0 /\ a₁ = 0 /\ b₁ = 0 /\ c₁ = 0 /\
    a₂ = 0 /\ b₂ = 0 /\ c₂ = 0 /\ a₃ = 0 /\ b₃ = 0 /\ c₃ = 0
private def expand34 (e r L a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : F[X]) : F[X][X] :=
  C (e ^ 2) * here a₀ + C (r * e) * here b₀ + C (r ^ 2) * here c₀ +
  C (L * e ^ 2) * here a₁ + C (L * r * e) * here b₁ + C (L * r ^ 2) * here c₁ +
  C (L ^ 2 * e ^ 2) * here a₂ + C (L ^ 2 * r * e) * here b₂ + C (L ^ 2 * r ^ 2) * here c₂ +
  C (L ^ 3 * e ^ 2) * here a₃ + C (L ^ 3 * r * e) * here b₃ + C (L ^ 3 * r ^ 2) * here c₃
private theorem kill34 [PerfectRing F 2] {e r L : F[X]} (ind : Independent34 e r L)
    (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : F[X])
    (van : (X + C X) ^ 256 ∣ expand34 e r L a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃) :
    a₀ = 0 /\ b₀ = 0 /\ c₀ = 0 /\ a₁ = 0 /\ b₁ = 0 /\ c₁ = 0 /\
    a₂ = 0 /\ b₂ = 0 /\ c₂ = 0 /\ a₃ = 0 /\ b₃ = 0 /\ c₃ = 0 := by
  have pass (t : ℕ) :
      residue 256 t a₀ = 0 /\ residue 256 t b₀ = 0 /\ residue 256 t c₀ = 0 /\
      residue 256 t a₁ = 0 /\ residue 256 t b₁ = 0 /\ residue 256 t c₁ = 0 /\
      residue 256 t a₂ = 0 /\ residue 256 t b₂ = 0 /\ residue 256 t c₂ = 0 /\
      residue 256 t a₃ = 0 /\ residue 256 t b₃ = 0 /\ residue 256 t c₃ = 0 := by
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
private theorem ident34 {e : F[X]} (w : Fin 3 -> Fin 4 -> F[X]) (hh : AddPoly h) (ll : AddPoly l) :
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
    (rt : Joint S R) (c : ℕ) (big : 24 * c < R.card) (de : S.e.natDegree <= c) (dp : p.natDegree <= c)
    (ind : Independent34 S.e (S.e * h + p) l)
    (w : Fin 3 -> Fin 4 -> F[X]) (dw : ∀ i j, (w i j).natDegree <= 22 * c)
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
    1408 * R.card <= 2097152 + 395 * S.U.natDegree := by
  let c := S.U.natDegree / 256
  by_cases small : R.card <= 24 * c
  · unfold c at small; omega
  have top := f.top
  have de : S.e.natDegree <= c := by unfold c; omega
  have dp : p.natDegree <= c := by unfold c; omega
  have ax := f.u4e dh (by decide) c (by omega)
  obtain ⟨_, _, pu, pv⟩ := f.pack le_rfl
  let B (z : Fin 3 × Fin 4 × Fin (22 * c + 1)) : F[X] :=
    h ^ z.1.val * S.U ^ z.2.1.val * (S.e ^ 256) ^ (3 - z.2.1.val) * X ^ z.2.2.val
  have pk (z) : Packed S 2 (3 * S.ℓ) (2 * c + 22 * c) (B z) := by
    have p1 : Packed S 2 0 (2 * c) (h ^ z.1.val) := by
      have q := (ax.1.pow (2 - z.1.val)).mul (ax.2.pow z.1.val)
      have hz : z.1.val <= 2 := by omega
      rw [one_pow, one_mul, mul_one, mul_one, mul_zero, mul_zero, zero_add,
        <- add_mul, Nat.sub_add_cancel hz] at q
      exact q
    have p2 : Packed S 0 (3 * S.ℓ) 0 (S.U ^ z.2.1.val * (S.e ^ 256) ^ (3 - z.2.1.val)) := by
      have q := (pu.pow z.2.1.val).mul (pv.pow (3 - z.2.1.val))
      rw [mul_zero, mul_zero, zero_add, <- add_mul, show z.2.1.val + (3 - z.2.1.val) = 3 by omega,
        f.len] at q
      rw [f.len]; exact q
    simpa only [B, add_zero, zero_add, <- mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
      (c' := 2 * c + 22 * c) (by omega)
  have deg (z) : (B z).natDegree <= 16384 + 3 * S.U.natDegree + 22 * c := by
    have d1 : (h ^ z.1.val).natDegree <= 16384 := by rw [natDegree_pow, dh]; omega
    have d2 : (S.U ^ z.2.1.val * (S.e ^ 256) ^ (3 - z.2.1.val)).natDegree <= 3 * S.U.natDegree := by
      apply natDegree_mul_le.trans
      rw [natDegree_pow, natDegree_pow, natDegree_pow]
      apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256 * S.e.natDegree <= S.U.natDegree by omega)) _).trans
      rw [<- add_mul, show z.2.1.val + (3 - z.2.1.val) = 3 by omega]
    unfold B
    rw [mul_assoc (h ^ z.1.val) (S.U ^ z.2.1.val)]
    exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow]; omega))
  have good (w : Fin 3 × Fin 4 × Fin (22 * c + 1) -> F) (nz : w ≠ 0) :
      (∑ z, C (w z) * B z) ≠ 0 := by
    intro hz
    let r (i : Fin 3) (j : Fin 4) : F[X] := row (fun t : Fin (22 * c + 1) => w (i, j, t))
    have van : (∑ i, ∑ j, r i j * h ^ i.val * S.U ^ j.val * (S.e ^ 256) ^ (3 - j.val)) = 0 := by
      rw [<- hz, Fintype.sum_prod_type]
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
private theorem loc34_zero_128 {w : Fin 3 -> Fin 4 -> F[X]} (f : Frame S 128 16384 h l p)
    (rel : (∑ i, ∑ j, w i j * h ^ i.val * S.U ^ j.val * (S.e ^ 128) ^ (3 - j.val)) = 0)
    (x : F) (hx : S.J.eval x = 0 /\ S.U.eval x = 0 /\ S.e.eval x ≠ 0) :
    X ^ 128 ∣ (loc34 w S.e p h l).map (evalRingHom x) := by
  let I := Ideal.span ({(X : F[X]) ^ 128} : Set F[X])
  let A := F[X] ⧸ I
  let q : F[X] →+* A := Ideal.Quotient.mk I
  rw [<- Ideal.mem_span_singleton, <- Ideal.Quotient.eq_zero_iff_mem]
  change q _ = 0
  rcases subsingleton_or_nontrivial A with hs | ht
  · exact Subsingleton.elim _ _
  letI : Nontrivial A := ht
  let σ : F →+* A := q.comp C
  let y := q X
  let a := σ x
  haveI : CharP A 2 := charP_of_injective_ringHom σ.injective 2
  have nil : y ^ (2 ^ 7) = 0 := by
    unfold y; rw [<- map_pow]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
  have ev (t : F[X]) : t.eval₂ σ a = σ (t.eval x) := eval₂_at_apply _ _
  have hu : IsUnit (S.e.eval₂ σ a) := by rw [ev]; exact (isUnit_iff_ne_zero.mpr hx.2.2).map σ
  have hj : S.e.eval₂ σ a * h.eval₂ σ a = p.eval₂ σ a := by
    have z : S.J.eval₂ σ a = 0 := by rw [ev, hx.1, map_zero]
    rw [f.ej, eval₂_add, eval₂_mul, mul_comm] at z
    simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
  have hh : S.e.eval₂ σ a * h.eval₂ σ y + p.eval₂ σ a = S.e.eval₂ σ a * h.eval₂ σ (a + y) := by
    rw [f.high A σ a y, <- hj, mul_add, add_comm]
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
  rw [<- mul_zero ((S.e.eval₂ σ a) ^ 2), <- vv]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [mul_pow, mul_pow]
  have ri := show i.val + (2 - i.val) = 2 by omega
  have rj := show j.val + (3 - j.val) = 3 by omega
  generalize (S.e.eval₂ σ a) = v
  have i2 : v ^ i.val * v ^ (2 - i.val) = v ^ 2 := by rw [<- pow_add, ri]
  have j2 : (v ^ (2 ^ 7)) ^ j.val * (v ^ (2 ^ 7)) ^ (3 - j.val) = v ^ 384 := by
    rw [<- pow_add, rj, <- pow_mul]; rfl
  linear_combination (w i j).eval₂ σ (a + y) * (h.eval₂ σ (a + y)) ^ i.val * (l.eval₂ σ y) ^ j.val *
    (v ^ 384 * i2 - v ^ 2 * j2)
def Independent34_128 (e r L : F[X]) : Prop :=
  ∀ a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : F[X],
    a₀ ^ 128 * e ^ 2 + b₀ ^ 128 * r * e + c₀ ^ 128 * r ^ 2 +
    a₁ ^ 128 * L * e ^ 2 + b₁ ^ 128 * L * r * e + c₁ ^ 128 * L * r ^ 2 +
    a₂ ^ 128 * L ^ 2 * e ^ 2 + b₂ ^ 128 * L ^ 2 * r * e + c₂ ^ 128 * L ^ 2 * r ^ 2 +
    a₃ ^ 128 * L ^ 3 * e ^ 2 + b₃ ^ 128 * L ^ 3 * r * e + c₃ ^ 128 * L ^ 3 * r ^ 2 = 0 ->
    a₀ = 0 /\ b₀ = 0 /\ c₀ = 0 /\ a₁ = 0 /\ b₁ = 0 /\ c₁ = 0 /\
    a₂ = 0 /\ b₂ = 0 /\ c₂ = 0 /\ a₃ = 0 /\ b₃ = 0 /\ c₃ = 0
private theorem kill34_128 [PerfectRing F 2] {e r L : F[X]} (ind : Independent34_128 e r L)
    (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : F[X])
    (van : (X + C X) ^ 128 ∣ expand34 e r L a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃) :
    a₀ = 0 /\ b₀ = 0 /\ c₀ = 0 /\ a₁ = 0 /\ b₁ = 0 /\ c₁ = 0 /\
    a₂ = 0 /\ b₂ = 0 /\ c₂ = 0 /\ a₃ = 0 /\ b₃ = 0 /\ c₃ = 0 := by
  have pass (t : ℕ) :
      residue 128 t a₀ = 0 /\ residue 128 t b₀ = 0 /\ residue 128 t c₀ = 0 /\
      residue 128 t a₁ = 0 /\ residue 128 t b₁ = 0 /\ residue 128 t c₁ = 0 /\
      residue 128 t a₂ = 0 /\ residue 128 t b₂ = 0 /\ residue 128 t c₂ = 0 /\
      residue 128 t a₃ = 0 /\ residue 128 t b₃ = 0 /\ residue 128 t c₃ = 0 := by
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
    (rt : Joint S R) (c : ℕ) (big : 24 * c < R.card) (de : S.e.natDegree <= c) (dp : p.natDegree <= c)
    (ind : Independent34_128 S.e (S.e * h + p) l)
    (w : Fin 3 -> Fin 4 -> F[X]) (dw : ∀ i j, (w i j).natDegree <= 22 * c)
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
    704 * R.card <= 2097152 + 203 * S.U.natDegree := by
  let c := S.U.natDegree / 128
  by_cases small : R.card <= 24 * c
  · unfold c at small; omega
  have top := f.top
  have de : S.e.natDegree <= c := by unfold c; omega
  have dp : p.natDegree <= c := by unfold c; omega
  have ax := f.u4e dh (by decide) c (by omega)
  obtain ⟨_, _, pu, pv⟩ := f.pack le_rfl
  let B (z : Fin 3 × Fin 4 × Fin (22 * c + 1)) : F[X] :=
    h ^ z.1.val * S.U ^ z.2.1.val * (S.e ^ 128) ^ (3 - z.2.1.val) * X ^ z.2.2.val
  have pk (z) : Packed S 2 (3 * S.ℓ) (2 * c + 22 * c) (B z) := by
    have p1 : Packed S 2 0 (2 * c) (h ^ z.1.val) := by
      have q := (ax.1.pow (2 - z.1.val)).mul (ax.2.pow z.1.val)
      have hz : z.1.val <= 2 := by omega
      rw [one_pow, one_mul, mul_one, mul_one, mul_zero, mul_zero, zero_add,
        <- add_mul, Nat.sub_add_cancel hz] at q
      exact q
    have p2 : Packed S 0 (3 * S.ℓ) 0 (S.U ^ z.2.1.val * (S.e ^ 128) ^ (3 - z.2.1.val)) := by
      have q := (pu.pow z.2.1.val).mul (pv.pow (3 - z.2.1.val))
      rw [mul_zero, mul_zero, zero_add, <- add_mul, show z.2.1.val + (3 - z.2.1.val) = 3 by omega,
        f.len] at q
      rw [f.len]; exact q
    simpa only [B, add_zero, zero_add, <- mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
      (c' := 2 * c + 22 * c) (by omega)
  have deg (z) : (B z).natDegree <= 32768 + 3 * S.U.natDegree + 22 * c := by
    have d1 : (h ^ z.1.val).natDegree <= 32768 := by rw [natDegree_pow, dh]; omega
    have d2 : (S.U ^ z.2.1.val * (S.e ^ 128) ^ (3 - z.2.1.val)).natDegree <= 3 * S.U.natDegree := by
      apply natDegree_mul_le.trans
      rw [natDegree_pow, natDegree_pow, natDegree_pow]
      apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 128 * S.e.natDegree <= S.U.natDegree by omega)) _).trans
      rw [<- add_mul, show z.2.1.val + (3 - z.2.1.val) = 3 by omega]
    unfold B
    rw [mul_assoc (h ^ z.1.val) (S.U ^ z.2.1.val)]
    exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow]; omega))
  have good (w : Fin 3 × Fin 4 × Fin (22 * c + 1) -> F) (nz : w ≠ 0) :
      (∑ z, C (w z) * B z) ≠ 0 := by
    intro hz
    let r (i : Fin 3) (j : Fin 4) : F[X] := row (fun t : Fin (22 * c + 1) => w (i, j, t))
    have van : (∑ i, ∑ j, r i j * h ^ i.val * S.U ^ j.val * (S.e ^ 128) ^ (3 - j.val)) = 0 := by
      rw [<- hz, Fintype.sum_prod_type]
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
end
end ProximityPrize.SubmissionBinaryLower.ucG.uvA
end
section
section UnitNarrow62LowSlope
section EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw
variable {F : Type} [Field F] [CharP F 2]
private theorem wlin :
    atIndex coW62 0 + coh62 * atIndex coV62 0 =
    (cod62 + cog62 * coj62) * atIndex low6 0 := by decide +kernel
private theorem tlin : atIndex coT62 0 = coj62 * atIndex low6 0 := by decide +kernel
theorem uBNv (η : BF64 →+* F) (g:F[X]) (dg:g.natDegree=0)
    (nz:C (η cod62)-(C (η cog62)+g)*C (η coj62)≠0) :
    (linear η coW62+C (η coh62)*linear η coV62+g*linear η coT62).derivative≠0 := by
  intro bad
  have e := congrArg (fun p:F[X] => p.coeff 0) bad
  rw [eq_C_of_natDegree_eq_zero dg] at nz e
  rw [CharTwo.sub_eq_add,<- map_add,<- map_mul,<- map_add] at nz
  have non : η cod62 + (η cog62 + g.coeff 0) * η coj62 ≠ 0 :=
    fun h => nz (by rw [h,map_zero])
  have first (xs : List BF64) : (linear η xs).coeff 1 = η (atIndex xs 0) :=
    uek η xs 0
  rw [coeff_derivative, coeff_zero] at e
  simp only [Nat.cast_zero,zero_add,one_mul,mul_one,coeff_add,coeff_C_mul,first] at e
  have ww := congrArg η wlin
  simp only [map_add,map_mul] at ww
  rw [ww,tlin,map_mul] at e
  exact mul_ne_zero non ((map_ne_zero η).mpr (by decide +kernel : atIndex low6 0 ≠ 0))
    (by linear_combination e)
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw
variable {F : Type} [Field F] [CharP F 2]
private theorem highMismatch :
    (cod62 - cog62*coj62)*atIndex coT62 6 ≠ coj62*atIndex (sq coV62) 6 := by
  rw [CharTwo.sub_eq_add]
  decide +kernel
theorem uCWF (η : BF64 →+* F) (P Q:F[X]) (dP:P.natDegree=0) (dQ:Q.natDegree=0)
    (U:F[X]) (eq:linear η coW62 + C (η coh62)*linear η coV62 +
      P*linear η coT62 + Q + U^2=0) :
    C (η cog62)+P ≠ 0 /\ 0<(linear η coV62 + U).natDegree := by
  have ds : (U^2).derivative=0 := by
    rw [pow_two, derivative_mul, mul_comm U, CharTwo.add_self_eq_zero]
  have de := congrArg derivative eq
  rw [derivative_add,ds,add_zero,derivative_add,eq_C_of_natDegree_eq_zero dQ,
    derivative_C,add_zero,map_zero] at de
  have same : C (η cod62)=(C (η cog62)+P)*C (η coj62) := by
    by_contra mis
    exact uBNv η P dP (sub_ne_zero.mpr mis) de
  constructor
  · intro zero
    rw [zero,zero_mul] at same
    exact C_ne_zero.mpr ((map_ne_zero η).mpr (by decide +kernel : cod62 ≠ 0)) same
  rw [eq_C_of_natDegree_eq_zero dP,<- map_add,<- map_mul] at same
  have fixed := C_injective same
  by_contra low
  have hi : ((linear η coV62 + U)^2).coeff (2^6)=0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow]; omega)
  have us : U^2 = linear η coW62 + C (η coh62)*linear η coV62 +
      P*linear η coT62 + Q := by
    apply sub_eq_zero.mp
    rw [CharTwo.sub_eq_add,add_comm,eq]
  have vs : (linear η coV62)^2=linear η (sq coV62) :=
    (ucw.lsq (C.comp η) coV62 Polynomial.X).symm
  have w0 : (linear η coW62).coeff (2^6)=0 :=
    coeff_eq_zero_of_natDegree_lt ((ujC η coW62 4 (by decide)).trans_lt (by decide))
  have v0 : (linear η coV62).coeff (2^6)=0 :=
    coeff_eq_zero_of_natDegree_lt ((ujC η coV62 5 (by decide)).trans_lt (by decide))
  have q0 : Q.coeff (2^6)=0 := coeff_eq_zero_of_natDegree_lt (by rw [dQ]; decide)
  rw [add_pow_char _ _ 2,vs,us,eq_C_of_natDegree_eq_zero dP] at hi
  simp only [coeff_add,coeff_C_mul,w0,v0,q0,mul_zero,zero_add,add_zero,uek] at hi
  have rel : η (atIndex (sq coV62) 6)=P.coeff 0 * η (atIndex coT62 6) := by
    apply sub_eq_zero.mp
    rw [CharTwo.sub_eq_add]
    exact hi
  apply highMismatch
  apply η.injective
  rw [map_mul,map_sub,map_mul,map_mul,rel,fixed]
  ring
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end UnitNarrow62LowSlope
section UnitNarrow62Tall
section EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]
noncomputable section
private theorem Padd {a b : F[X]} (u : udn a) (v : udn b) : udn (a+b) :=
 u2Q u v
private theorem Pmul {a b : F[X]} (u : udn a) (v : udn b) : udn (a*b) :=
 uAiU u v
private theorem Psub {a b : F[X]} (u : udn a) (v : udn b) : udn (a-b) := by
 rw [sub_eq_add_neg,CharTwo.neg_eq]
 exact Padd u v
private def Free (p q r s u v w z : F[X]) : Prop :=
 ∀ ⦃a b c d e f g h : F[X]⦄,
 udn a -> udn b -> udn c -> udn d -> udn e -> udn f -> udn g -> udn h ->
 a*p+b*q+c*r+d*s+e*u+f*v+g*w+h*z=0 ->
 a=0/\b=0/\c=0/\d=0/\e=0/\f=0/\g=0/\h=0
private theorem baseFree {p q r s u v w z : F[X]} {k t:ℕ}
 (pn:p≠0) (dp:p.natDegree=k) (dq:q.natDegree=k+128)
 (dr:r.natDegree=k+64) (ds:s.natDegree=k+t)
 (du:u.natDegree=k+192) (dv:v.natDegree=k+128+t)
 (dw:w.natDegree=k+64+t) (dz:z.natDegree=k+192+t)
 (tp:0<t) (tl:t<64) : Free p q r s u v w z := by
 intro a b c d e f g h pa pb pc pd pe pf pg ph he
 obtain ⟨a,rfl⟩ := pa
 obtain ⟨b,rfl⟩ := pb
 obtain ⟨c,rfl⟩ := pc
 obtain ⟨d,rfl⟩ := pd
 obtain ⟨e,rfl⟩ := pe
 obtain ⟨f,rfl⟩ := pf
 obtain ⟨g,rfl⟩ := pg
 obtain ⟨h,rfl⟩ := ph
 let m:=if t=1 then 2 else 1
 have mm : m≠t /\ 0<m /\ m<64 := by unfold m;split <;>omega
 have nz {A : F[X]} {n:ℕ} (bd:A.natDegree=n) (pos:0<n) : A≠0 := by
  intro x;rw [x,natDegree_zero] at bd;omega
 have sep : Function.Injective (fun j:Fin 9 =>
  ![p.natDegree,q.natDegree,r.natDegree,s.natDegree,u.natDegree,v.natDegree,w.natDegree,z.natDegree,
    ((Polynomial.X:F[X])^(k+m)).natDegree] j%256) := by
   rw [dp,dq,dr,ds,du,dv,dw,dz,natDegree_X_pow]
   let T : Fin 9 -> ℕ := ![0,128,64,t,192,128+t,64+t,192+t,m]
   have ih : Function.Injective T := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [T] <;> omega
   have bd (x:Fin 9):T x < 256 := by fin_cases x <;> simp [T] <;> omega
   have eq : ![k,k+128,k+64,k+t,k+192,k+128+t,k+64+t,k+192+t,k+m]=
    fun j => k+T j := by funext j;fin_cases j <;> simp [T,add_assoc]
   intro i j h
   rw [eq] at h
   change (k+T i)%256=(k+T j)%256 at h
   have := bd i
   have := bd j
   apply ih
   omega
 obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_⟩ :=
  indep9 a b c d e f g h 0 p q r s u v w z _ ⟨pn,nz dq (by omega),nz dr (by omega),nz ds (by omega),
    nz du (by omega),nz dv (by omega),nz dw (by omega),nz dz (by omega),pow_ne_zero _ X_ne_zero⟩
    sep (by simp [he])
 simp
private theorem gram31 {A M E L T a D j : F[X]} {v:ℕ} (en:E≠0)
 (dl:L.natDegree=128) (dt:T.natDegree=64)
 (dA:A.natDegree=E.natDegree+64) (dM:M.natDegree=2*E.natDegree+v)
 (da:a.natDegree=0) (dD:D.natDegree=0) (dj:j.natDegree=0)
 (vp:0<v) (vl:v<64) :
 Free (E^3) (L*E^3) (A*E^2) (M*E)
  (L*A*E^2+a*T*E^3) (L*M*E+D*T*E^3) (A*M-a*D*T*E^3)
  (L*(A*M)+a*T*M*E+D*T*A*E^2+a*D*L*T*E^3-a*D*j*T*E^3) := by
 have nz {B : F[X]} {n:ℕ} (bd:B.natDegree=n) (pos:0<n) : B≠0 := by
  intro x;rw [x,natDegree_zero] at bd;omega
 have ln := nz dl (by decide)
 have an := nz dA (by omega)
 have mn := nz dM (by omega)
 have e2 := pow_ne_zero 2 en
 have e3 := pow_ne_zero 3 en
 have f2 := natDegree_pow E 2
 have f3 := natDegree_pow E 3
 have am := natDegree_mul an mn
 have amn := mul_ne_zero an mn
 have r1 := natDegree_mul ln e3
 have r2 := natDegree_mul an e2
 have r3 := natDegree_mul mn en
 have r4 := natDegree_mul (mul_ne_zero ln an) e2
 have r5 := natDegree_mul (mul_ne_zero ln mn) en
 have r7 := natDegree_mul ln amn
 rw [natDegree_mul ln an] at r4
 rw [natDegree_mul ln mn] at r5
 have cost {u x : F[X]} {n m : ℕ} (hu:u.natDegree<=n) (hx:x.natDegree<=m) :
   (u*x).natDegree<=n+m := natDegree_mul_le.trans (Nat.add_le_add hu hx)
 have t4 := cost (cost da.le dt.le) f3.le
 have t5 := cost (cost dD.le dt.le) f3.le
 have t6 := cost (cost (cost da.le dD.le) dt.le) f3.le
 have t71 := cost (cost (cost da.le dt.le) dM.le) (le_refl E.natDegree)
 have t72 := cost (cost (cost dD.le dt.le) dA.le) f2.le
 have t73 := cost (cost (cost (cost da.le dD.le) dl.le) dt.le) f3.le
 have t74 := cost (cost (cost (cost da.le dD.le) dj.le) dt.le) f3.le
 refine baseFree (k:=3*E.natDegree) (t:=v) e3 f3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ vp vl
 · omega
 · omega
 · omega
 · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
 · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
 · rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
 have a1 := natDegree_add_eq_left_of_natDegree_lt (show (a*T*M*E).natDegree < (L*(A*M)).natDegree by omega)
 have a2 := natDegree_add_eq_left_of_natDegree_lt
    (show (D*T*A*E^2).natDegree < (L*(A*M)+a*T*M*E).natDegree by omega)
 have a3 := natDegree_add_eq_left_of_natDegree_lt
    (show (a*D*L*T*E^3).natDegree < (L*(A*M)+a*T*M*E+D*T*A*E^2).natDegree by omega)
 rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)]
 omega
private def uAoA (E L P Q : F[X]) : Prop :=
 ∀ ⦃x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : F[X]⦄,
   udn x₀ -> udn x₁ -> udn x₂ -> udn x₃ ->
   udn y₀ -> udn y₁ -> udn y₂ -> udn y₃ ->
   (x₀+y₀*L)*E^3+(x₁+y₁*L)*P*E^2+(x₂+y₂*L)*Q*E+(x₃+y₃*L)*P*Q=0 ->
   x₀=0/\x₁=0/\x₂=0/\x₃=0/\y₀=0/\y₁=0/\y₂=0/\y₃=0
private theorem uCbu {A M E L T a D j k : F[X]} {v:ℕ} (en:E≠0)
 (dl:L.natDegree=128) (dt:T.natDegree=64)
 (dA:A.natDegree=E.natDegree+64) (dM:M.natDegree=2*E.natDegree+v)
 (da:a.natDegree=0) (dD:D.natDegree=0) (dj:j.natDegree=0)
 (vp:0<v) (vl:v<64) (pa:udn a) (pD:udn D) (pj:udn j) (pk:udn k)
 (ll:L^2=T+j*L+k) : uAoA E L (A+a*L*E) (M+D*L*E^2) := by
 intro x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ he
 have gram := gram31 en dl dt dA dM da dD dj vp vl
 have aq := Pmul pa q₃
 have dq := Pmul pD q₃
 have ad := Pmul pa pD
 have z := Padd (Padd (Padd (Pmul pa q₁) (Pmul pD q₂)) (Pmul ad p₃))
    (Pmul (Pmul ad pj) q₃)
 have w := Padd (Padd (Padd (Pmul pa p₁) (Pmul pD p₂)) q₀) (Pmul (Pmul ad pk) q₃)
 have ans := gram (Padd p₀ (Pmul z pk)) (Padd w (Pmul z pj))
  (Padd p₁ (Pmul dq pk)) (Padd p₂ (Pmul aq pk))
  (Padd (Padd q₁ (Pmul pD p₃)) (Pmul dq pj))
  (Padd (Padd q₂ (Pmul pa p₃)) (Pmul aq pj))
  p₃ q₃ (by
   linear_combination he -
    ((a*y₁+D*y₂+a*D*x₃+a*D*j*y₃)*E^3 +
    y₃*(a*M*E+D*A*E^2+a*D*L*E^3))*ll)
 obtain ⟨z0,z1,z2,z3,z4,z5,rfl,rfl⟩ := ans
 simp only [mul_zero,zero_mul,add_zero] at z2 z3 z4 z5
 simp only [z2,z3,z4,z5,mul_zero,zero_mul,add_zero,zero_add] at z0 z1
 exact ⟨z0,z2,z3,rfl,z1,z4,z5,rfl⟩
private theorem uDjW {E L P Q R b c g u : F[X]}
 (nst : uAoA E L P Q) (bn : b≠0) (pb : udn b) (pc : udn c)
 (pg : udn g) (pu : udn u)
 (eqP : P=R-c*E) (eqQ : Q=b*R^2-g*R*E+(g*c-b*u)*E^2) :
 uvA.u56 E R L := by
 intro a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ he
 let x₀:=a₀^256
 let x₁:=a₁^256
 let x₂:=a₂^256
 let x₃:=a₃^256
 let y₀:=b₀^256
 let y₁:=b₁^256
 let y₂:=b₂^256
 let y₃:=b₃^256
 have src : (x₀+y₀*L)*E^3+(x₁+y₁*L)*R*E^2+(x₂+y₂*L)*R^2*E+(x₃+y₃*L)*R^3=0 := by
  unfold x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃
  linear_combination he
 clear he
 have pw (x : F[X]) : udn (x^256) := ⟨_,rfl⟩
 have mx := Psub (Pmul pg pc) (Pmul pb pu)
 have gb := Padd pg (Pmul pc pb)
 have ms := Padd mx (Pmul pc pg)
 have bb := Pmul pb pb
 have f₃ : udn (b*x₃) := Pmul pb (pw _)
 have f₂ : udn (b*x₂+(g+c*b)*x₃) := Padd (Pmul pb (pw _)) (Pmul gb (pw _))
 have f₁ := Psub (Padd (Pmul bb (pw a₁)) (Pmul pg f₂)) (Pmul ms f₃)
 have f₀ := Padd (Psub (Padd (Pmul bb (pw a₀)) (Pmul pc f₁)) (Pmul mx f₂))
     (Pmul (Pmul pc mx) f₃)
 have g₃ : udn (b*y₃) := Pmul pb (pw _)
 have g₂ : udn (b*y₂+(g+c*b)*y₃) := Padd (Pmul pb (pw _)) (Pmul gb (pw _))
 have g₁ := Psub (Padd (Pmul bb (pw b₁)) (Pmul pg g₂)) (Pmul ms g₃)
 have g₀ := Padd (Psub (Padd (Pmul bb (pw b₀)) (Pmul pc g₁)) (Pmul mx g₂))
     (Pmul (Pmul pc mx) g₃)
 have resp := nst f₀ f₁ f₂ f₃ g₀ g₁ g₂ g₃ (by
  rw [eqP,eqQ]
  change (a₀^256 + b₀^256*L)*E^3+(a₁^256+b₁^256*L)*R*E^2+
    (x₂+y₂*L)*R^2*E+(x₃+y₃*L)*R^3=0 at src
  linear_combination b*b*src)
 obtain ⟨A0,A1,A2,A3,B0,B1,B2,B3⟩ := resp
 simp only [x₂,x₃,y₂,y₃,bn,mul_eq_zero,or_false,false_or,pow_eq_zero_iff (by decide : 256 ≠ 0)] at A3 B3
 simp only [x₂,x₃,y₂,y₃,A3,B3,zero_pow (by decide : 256 ≠ 0),mul_zero,add_zero,bn,
   mul_eq_zero,false_or,pow_eq_zero_iff (by decide : 256 ≠ 0)] at A2 B2
 simp only [x₂,x₃,y₂,y₃,A2,A3,B2,B3,zero_pow (by decide : 256 ≠ 0),mul_zero,add_zero,sub_zero,bn,
   mul_eq_zero,false_or,pow_eq_zero_iff (by decide : 256 ≠ 0)] at A1 B1
 simp only [x₂,x₃,y₂,y₃,A1,A2,A3,B1,B2,B3,zero_pow (by decide : 256 ≠ 0),mul_zero,add_zero,sub_zero,bn,
   mul_eq_zero,false_or,pow_eq_zero_iff (by decide : 256 ≠ 0)] at A0 B0
 exact ⟨A0,A1,A2,A3,B0,B1,B2,B3⟩
theorem uAz6 {E L T R V W a b c d g h u j k : F[X]} {v:ℕ}
 (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
 (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree<=2*E.natDegree)
 (vp:0<v) (vl:v<64) (bn:b≠0) (Dn:b*h-g≠0)
 (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
 (dh:h.natDegree=0) (dj:j.natDegree=0)
 (pa:udn a) (pb:udn b) (pj:udn j) (pk:udn k)
 (pc:udn c) (pd:udn d) (pg:udn g) (ph:udn h) (pu:udn u)
 (ll:L^2=T+j*L+k)
 (rv:R=V+(a*L+b*T+c)*E)
 (rw0:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2) :
 uvA.u56 E R L := by
 let A := V+b*T*E
 let M := (b*h-g)*V*E+b*W
 let D := b*d-g*a
 have nd {p q : F[X]} (dp:p.natDegree=0) (dq:q.natDegree=0) : (p*q).natDegree=0 :=
    Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
 have sub {p q : F[X]} (dp:p.natDegree=0) (dq:q.natDegree=0) : (p-q).natDegree=0 :=
    Nat.eq_zero_of_le_zero ((natDegree_sub_le _ _).trans (by omega))
 have nD : D.natDegree=0 := sub (nd db dd) (nd dg da)
 have tn : T≠0 := by intro z;rw [z,natDegree_zero] at dt;omega
 have vn : V≠0 := by intro z;rw [z,natDegree_zero] at dv;omega
 have dA : A.natDegree=E.natDegree+64 := by
  have t := natDegree_mul (mul_ne_zero bn tn) en
  rw [natDegree_mul bn tn] at t
  unfold A
  rw [natDegree_add_eq_right_of_natDegree_lt (by omega)]
  omega
 have dM : M.natDegree=2*E.natDegree+v := by
  have t := natDegree_mul (mul_ne_zero Dn vn) en
  rw [natDegree_mul Dn vn,sub (nd db dh) dg] at t
  have u := natDegree_mul_le (p:=b) (q:=W)
  unfold M
  rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]
  omega
 have base := uCbu en dl dt dA dM da nD dj vp vl pa
   (Psub (Pmul pb pd) (Pmul pg pa)) pj pk ll
 apply uDjW base bn pb pc pg pu
 · unfold A
   rw [rv]
   ring
 · unfold M D
   rw [rw0,rv]
   ring
end
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7500
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw uoI
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]
noncomputable section
private theorem drop62 (A B : F[X]) (hb:0<B.natDegree) :
    ∃ K:F[X], K.natDegree=0 /\ (A-K*B).natDegree<=A.natDegree /\ (A-K*B).natDegree≠B.natDegree /\
       ((A-K*B)=A \/ (A-K*B).natDegree<B.natDegree) := by
  by_cases eq:A.natDegree=B.natDegree
  · let K:=C (A.leadingCoeff/B.leadingCoeff)
    have b:B≠0:=by intro e;rw[e,natDegree_zero] at hb;omega
    have r:(A-K*B).coeff B.natDegree=0:=by
      unfold K
      rw[coeff_sub,coeff_C_mul,<-eq,coeff_natDegree,eq,coeff_natDegree,
        div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr b),sub_self]
    have l:(A-K*B).natDegree<=A.natDegree:=
      (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le ..).trans eq.ge))
    have n:(A-K*B).natDegree≠B.natDegree:=by
      intro h
      rw[<-h,coeff_natDegree,leadingCoeff_eq_zero] at r
      rw [r,natDegree_zero] at h
      omega
    exact ⟨K,natDegree_C _,l,n,.inr (by omega)⟩
  exact ⟨0,by simp,by simp,by simpa using eq,Or.inl (by simp)⟩
private theorem uAt4 (A B D:F[X]) (hb:0<B.natDegree) (hd:0<D.natDegree)
    (h:D.natDegree<B.natDegree) :
    ∃ K J:F[X], K.natDegree=0 /\ J.natDegree=0 /\ (A-K*B-J*D).natDegree<=A.natDegree /\
       (A-K*B-J*D).natDegree≠B.natDegree /\ (A-K*B-J*D).natDegree≠D.natDegree := by
  obtain ⟨K,k,kl,kn,_⟩:=drop62 A B hb
  obtain ⟨J,j,jl,jn,t⟩:=drop62 (A-K*B) D hd
  refine ⟨K,J,k,j,jl.trans kl,?_,jn⟩
  rcases t with t | t
  · rw[t];exact kn
  omega
theorem uAt5 (A B D:F[X]) (hb:0<B.natDegree) (hd:0<D.natDegree)
    (h:D.natDegree≠B.natDegree) :
    ∃ K J:F[X], K.natDegree=0 /\ J.natDegree=0 /\ (A-K*B-J*D).natDegree<=A.natDegree /\
       (A-K*B-J*D).natDegree≠B.natDegree /\ (A-K*B-J*D).natDegree≠D.natDegree := by
  rcases lt_or_gt_of_ne h with lt|gt
  · exact uAt4 A B D hb hd lt
  obtain ⟨J,K,j,k,t,b,d⟩:=uAt4 A D B hd hb gt
  refine ⟨K,J,k,j,?_⟩
  rw[sub_right_comm]
  exact ⟨t,d,b⟩
theorem u6g [IsAlgClosed F] {A:F[X]} (d:A.natDegree=0) : udn A := by
  rw [eq_C_of_natDegree_eq_zero d]
  obtain ⟨q,e⟩ := IsAlgClosed.exists_pow_nat_eq (A.coeff 0) (n:=256) (by decide)
  exact ⟨C q, by rw [<-map_pow,e]⟩
private theorem low32 (η:BF64 →+* F) {e p K A B J:F[X]}
    (he:0<e.natDegree) (cop:IsCoprime p e)
    (k:K.natDegree=0) (a:A.natDegree=0) (b:B.natDegree=0) (j:J.natDegree=0)
    (V W:F[X]) (v:V=e*linear η coV62+p-K*e)
    (w:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-A*(linear η coT62*e^2)-B*(V*e)-J*e^2)
    (low:W.natDegree<e.natDegree):
    C (η coh62)+B=0 /\ C (η cog62)+A≠0 /\ e.natDegree<V.natDegree := by
  obtain ⟨U,R,rl,eq⟩:=uASy e p he
  have en:e≠0:=by intro z;rw[z,natDegree_zero] at he;omega
  have rn:R≠0:=by
    intro z
    have nd:e∣p:=⟨U,by rw[<-eq,z,zero_add]⟩
    have uni:=cop.isUnit_of_dvd' nd (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit uni
    omega
  let H:=C (η coh62)+B
  let P:=linear η coW62+U^2-C (η coh62)*U-A*linear η coT62-B*(linear η coV62+U-K)-J
  have id:W=e^2*P+(R^2-H*R*e):=by
    rw[w,v,<-eq,add_pow_char _ _ 2];unfold H P;ring
  have dh:H.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le b.le))
  have dv:(R^2-H*R*e).natDegree<2*e.natDegree:=by
    have dn:=(natDegree_mul_le (p:=H*R) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw [natDegree_pow]
    omega
  have pz:P=0:=by
    by_contra hp
    have d:=natDegree_mul (pow_ne_zero 2 en) hp
    rw[natDegree_pow] at d
    rw[id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at low
    omega
  have hz:H=0:=by
    by_contra hn
    have d:=natDegree_mul (mul_ne_zero hn rn) en
    rw[natDegree_mul hn rn,dh] at d
    have:=natDegree_pow R 2
    rw[id,pz,mul_zero,zero_add,natDegree_sub_eq_right_of_natDegree_lt (by omega)] at low
    omega
  have eb:B=C (η coh62):=by
    rw [eq_neg_of_add_eq_zero_right hz,CharTwo.neg_eq]
  have q:linear η coW62+C (η coh62)*linear η coV62+A*linear η coT62+(J+B*K)+U^2=0:=by
    unfold P at pz
    rw[eb] at pz ⊢
    simp only[sub_eq_add_neg,CharTwo.neg_eq] at pz
    linear_combination pz-C (η coh62)*U*CharTwo.two_eq_zero (R:=F[X])
  have lowj:(J+B*K).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_add_le _ _).trans (max_le j.le (natDegree_mul_le.trans (by omega))))
  obtain ⟨n,t⟩:=uCWF η A (J+B*K) a lowj U q
  refine ⟨hz,n,?_⟩
  have deg:0<(linear η coV62+U-K).natDegree:=by
    rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];exact t
  have pn:linear η coV62+U-K≠0:=by intro z;rw[z,natDegree_zero] at deg;omega
  have dm:=natDegree_mul en pn
  have ve:V=e*(linear η coV62+U-K)+R:=by
    rw[v,<-eq];ring
  rw[ve,natDegree_add_eq_left_of_natDegree_lt (by omega)]
  omega
private theorem uDcv (η:BF64 →+* F) (A:F[X]) (ha:A.natDegree=0) :
    let P:=(linear η coV62)^2-A*linear η coT62
    P.natDegree<=32 \/ 64<=P.natDegree:=by
  intro P
  by_cases h:P.natDegree<=32
  · exact Or.inl h
  right
  have nz:P≠0:=by intro eq;rw[eq,natDegree_zero] at h;omega
  have k:P.coeff P.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr nz
  have se:(linear η coV62)^2=linear η (ucw.sq coV62):=by
    unfold linear;rw[lsq]
  have s:Sparse P:=by
    intro n hn nn
    unfold P at nn
    rw[se,coeff_sub,eq_C_of_natDegree_eq_zero ha,coeff_C_mul] at nn
    by_cases x:(linear η (ucw.sq coV62)).coeff n=0
    · exact ueW η coT62 n hn (by intro t;rw[x,t,mul_zero,sub_zero] at nn;contradiction)
    exact ueW _ _ _ hn x
  obtain ⟨j,hj⟩:=s _ (by omega) k
  obtain l|l:=le_or_gt j 5
  · have:=Nat.pow_le_pow_right (by decide:0<2) l
    omega
  have:=Nat.pow_le_pow_right (by decide:0<2) (show 6<=j by omega)
  omega
private theorem uAp5 (η:BF64 →+* F) {e p K A B J:F[X]}
    (en:e≠0) (gap:p.natDegree=e.natDegree+32)
    (k:K.natDegree=0) (a:A.natDegree=0) (b:B.natDegree=0) (j:J.natDegree=0)
    (V W:F[X]) (v:V=e*linear η coV62+p-K*e)
    (w:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-A*(linear η coT62*e^2)-B*(V*e)-J*e^2)
    (d:W.natDegree<2*e.natDegree+64) (q:V.natDegree<=e.natDegree):
    W.natDegree<=2*e.natDegree+32:=by
  let P:=(linear η coV62)^2-A*linear η coT62
  let R:=e^2*linear η coW62+(V+K*e)^2-C (η coh62)*p*e-B*(V*e)-J*e^2
  have id:W=P*e^2+R:=by
    unfold P R
    rw[w,v,sub_add_cancel,add_pow_char _ _ 2]
    linear_combination -(linear η coV62*e)^2*CharTwo.two_eq_zero (R:=F[X])
  have dw:(linear η coW62).natDegree<=16:=ujC η coW62 4 (by decide)
  have de:=natDegree_pow e 2
  have d1:(K*e).natDegree<=e.natDegree:=natDegree_mul_le.trans (by omega)
  have d2:(V+K*e).natDegree<=e.natDegree:=(natDegree_add_le _ _).trans (max_le q d1)
  have dr:R.natDegree<=2*e.natDegree+32:=by
    unfold R
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le ((natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le (natDegree_mul_le.trans (by omega)) ?_)) ?_)) ?_)) (natDegree_mul_le.trans (by omega)))
    · rw[natDegree_pow];omega
    · exact natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
    · exact natDegree_mul_le.trans ((Nat.add_le_add le_rfl natDegree_mul_le).trans (by omega))
  rcases uDcv η A a with x|x
  · change P.natDegree<=32 at x
    rw[id]
    exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) dr)
  change 64<=P.natDegree at x
  have pn:P≠0:=by intro t;rw[t,natDegree_zero] at x;omega
  have d3:=natDegree_mul pn (pow_ne_zero 2 en)
  rw[id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at d
  omega
theorem uDih75 [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0) (cop:IsCoprime p e)
    (lo:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))
    (hi:e.natDegree <= 31) (gap:p.natDegree=e.natDegree+32) :
    uvA.Independent e (e*linear η high6+p) (linear η low6) \/
      (12288<=256*p.natDegree /\ uvA.u56 e (e*linear η high6+p) (linear η low6)):=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=uASq η
  let L:=linear η low6
  let R:=e*linear η high6+p
  have dl:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2
  have dj:j.natDegree=0:=by rw[ej,natDegree_C]
  have he:0<e.natDegree:=by omega
  have wt:=pow_ne_zero 2 en
  have e2:=natDegree_pow e 2
  obtain ⟨K,dK,dv,nv,_⟩:=drop62 (e*V₀+p) e he
  let V:=e*V₀+p-K*e
  change V.natDegree≠e.natDegree at nv
  have dv1:V.natDegree<=e.natDegree+32:=
    dv.trans ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) gap.le))
  have vn:V≠0:=by
    intro vz
    have nd:e∣p:=⟨K-V₀,by unfold V at vz;linear_combination vz⟩
    have uni:=cop.isUnit_of_dvd' nd (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit uni
    omega
  have t0:T≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
  have td:=natDegree_mul t0 wt
  let W₁:=e^2*W₀+p^2-h*p*e
  have ds:W₁.natDegree<=2*e.natDegree+64:=by
    unfold W₁
    have:=natDegree_pow p 2
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  obtain ⟨A,dA,la,na,_⟩:=drop62 W₁ (T*e^2) (by omega)
  have dw1:(W₁-A*(T*e^2)).natDegree<2*e.natDegree+64:=by omega
  have dve:=natDegree_mul vn en
  obtain ⟨B,J,dB,dJ,lw,ne,nu⟩:=uAt5 (W₁-A*(T*e^2)) (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=W₁-A*(T*e^2)-B*(V*e)-J*e^2
  have nw:W.natDegree<2*e.natDegree+64:=lw.trans_lt dw1
  change W.natDegree≠(V*e).natDegree at ne
  change W.natDegree≠(e^2).natDegree at nu
  have wn:W≠0:=by
    intro wz
    have nd:e∣p^2:=⟨-e*W₀+h*p+A*T*e+B*V+J*e,by unfold W W₁ at wz;linear_combination wz⟩
    have uni:=cop.pow_left (m:=2)
    have:=natDegree_eq_zero_of_isUnit (uni.isUnit_of_dvd' nd (dvd_refl e))
    omega
  have pv:V=e*linear η coV62+p-K*e:=by rw[<-eV]
  have pw:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-A*(linear η coT62*e^2)-B*(V*e)-J*e^2:=by
    rw[<-eW,<-eh,<-eT]
  have rv:R=V+(a*L+b*T+(c+K))*e:=by
    unfold V L R
    rw[rr]
    ring
  have rw0:R^2=W+(h+B)*(V*e)+(d*L+(g+A)*T+(u+J+h*K))*e^2:=by
    unfold W W₁ V L R
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have ph':udn (h+B):=u2Q ph (u6g dB)
  have pg':udn (g+A):=u2Q pg (u6g dA)
  have pc':udn (c+K):=u2Q pc (u6g dK)
  have pu':udn (u+J+h*K):=u2Q (u2Q pu (u6g dJ)) (uAiU ph (u6g dK))
  have dh':(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  have dg':(g+A).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))
  by_cases big:2*e.natDegree<W.natDegree+32
  · left
    have lt:W.natDegree<V.natDegree+e.natDegree+64:=by
      by_cases q:V.natDegree<=e.natDegree
      · have:=uAp5 η en gap dK dA dB dJ V W pv pw nw q;omega
      omega
    exact uBAw en dl dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) big
      (by omega) (by omega) (by omega) lt (by omega) (by omega) (by omega)
      an bn da db dd dg' dh' pa pb pj pk pm pn pc' pd pg' ph' pu' pt ll tt rv rw0
  right
  obtain ⟨hz,gn,q⟩:=low32 η he cop dK dA dB dJ V W pv pw (by omega)
  rw[<-eh] at hz
  rw[<-eg] at gn
  have D:b*(h+B)-(g+A)≠0:=by rw[hz,mul_zero,zero_sub];exact neg_ne_zero.mpr gn
  refine ⟨by omega,?_⟩
  exact uAz6 (v:=V.natDegree-e.natDegree) en dl dt (V:=V) (W:=W) (by omega)
    (by omega) (by omega) (by omega) bn D da db dd dg' dh' dj pa pb pj pk pc' pd pg' ph' pu' ll rv rw0
theorem uDih [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0) (cop:IsCoprime p e)
    (lo:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))
    (_hi:max e.natDegree p.natDegree <= 55) (gap:p.natDegree=e.natDegree+32) :
    uvA.Independent e (e*linear η high6+p) (linear η low6) \/
      (12288<=256*p.natDegree /\ uvA.u56 e (e*linear η high6+p) (linear η low6)):=
  uDih75 η en cop lo (by omega) gap
theorem uDih76_34 [IsAlgClosed F] (η : BF64 →+* F) {e p : F[X]} (en : e ≠ 0) (cop : IsCoprime p e)
    (he : 0 < e.natDegree) (hi : e.natDegree <= 31) (gap : p.natDegree = e.natDegree + 32) :
    uvA.Independent34 e (e * linear η high6 + p) (linear η low6) \/
      (12288 <= 256 * p.natDegree /\ uvA.u56 e (e * linear η high6 + p) (linear η low6)) := by
  obtain ⟨T, V₀, W₀, N, a, b, j, k, m, n, c, d, g, h, u, t,
    dt, dv0, dw0, dn, an, bn, Dn, da, db, dd, dg, dh, pa, pb, pj, pk, pm, pn, pc, pd, pg, ph, pu, pt,
    ll, tt, rr, ss, eT, eV, eW, eN, ea, eb, ej, ek, em, en0, ec, ed, eg, eh, eu, et⟩ := uASq η
  let L := linear η low6; let R := e * linear η high6 + p
  have dl : L.natDegree = 128 := udv η low6 7 ujt.1 ujt.2
  have dj : j.natDegree = 0 := by rw [ej, natDegree_C]
  have wt := pow_ne_zero 2 en
  have e2 := natDegree_pow e 2
  obtain ⟨K, dK, dv, nv, _⟩ := drop62 (e * V₀ + p) e he
  let V := e * V₀ + p - K * e
  change V.natDegree ≠ e.natDegree at nv
  have dv1 : V.natDegree <= e.natDegree + 32 :=
    dv.trans ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) gap.le))
  have vn : V ≠ 0 := by
    intro vz
    have nd : e ∣ p := ⟨K - V₀, by unfold V at vz; linear_combination vz⟩
    have uni := cop.isUnit_of_dvd' nd (dvd_refl e)
    have := natDegree_eq_zero_of_isUnit uni
    omega
  have t0 : T ≠ 0 := by intro z; rw [z, natDegree_zero] at dt; omega
  have td := natDegree_mul t0 wt
  let W₁ := e ^ 2 * W₀ + p ^ 2 - h * p * e
  have ds : W₁.natDegree <= 2 * e.natDegree + 64 := by
    unfold W₁
    have := natDegree_pow p 2
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  obtain ⟨A, dA, la, na, _⟩ := drop62 W₁ (T * e ^ 2) (by omega)
  have dw1 : (W₁ - A * (T * e ^ 2)).natDegree < 2 * e.natDegree + 64 := by omega
  have dve := natDegree_mul vn en
  obtain ⟨B, J, dB, dJ, lw, ne, nu⟩ := uAt5 (W₁ - A * (T * e ^ 2)) (V * e) (e ^ 2)
    (by omega) (by omega) (by omega)
  let W := W₁ - A * (T * e ^ 2) - B * (V * e) - J * e ^ 2
  have nw : W.natDegree < 2 * e.natDegree + 64 := lw.trans_lt dw1
  change W.natDegree ≠ (V * e).natDegree at ne
  change W.natDegree ≠ (e ^ 2).natDegree at nu
  have wn : W ≠ 0 := by
    intro wz
    have nd : e ∣ p ^ 2 := ⟨-e * W₀ + h * p + A * T * e + B * V + J * e, by unfold W W₁ at wz; linear_combination wz⟩
    have uni := cop.pow_left (m := 2)
    have := natDegree_eq_zero_of_isUnit (uni.isUnit_of_dvd' nd (dvd_refl e))
    omega
  have pv : V = e * linear η coV62 + p - K * e := by rw [<- eV]
  have pw : W = e ^ 2 * linear η coW62 + p ^ 2 - C (η coh62) * p * e - A * (linear η coT62 * e ^ 2) - B * (V * e) - J * e ^ 2 := by
    rw [<- eW, <- eh, <- eT]
  have rv : R = V + (a * L + b * T + (c + K)) * e := by unfold V L R; rw [rr]; ring
  have rw0 : R ^ 2 = W + (h + B) * (V * e) + (d * L + (g + A) * T + (u + J + h * K)) * e ^ 2 := by
    unfold W W₁ V L R; rw [add_pow_char _ _ 2, mul_pow, ss]; ring
  have ph' : udn (h + B) := u2Q ph (u6g dB)
  have pg' : udn (g + A) := u2Q pg (u6g dA)
  have pc' : udn (c + K) := u2Q pc (u6g dK)
  have pu' : udn (u + J + h * K) := u2Q (u2Q pu (u6g dJ)) (uAiU ph (u6g dK))
  have dh' : (h + B).natDegree = 0 := Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  have dg' : (g + A).natDegree = 0 := Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))
  by_cases big : 2 * e.natDegree < W.natDegree + 32
  · left
    have lt : W.natDegree < V.natDegree + e.natDegree + 64 := by
      by_cases q : V.natDegree <= e.natDegree
      · have := uAp5 η en gap dK dA dB dJ V W pv pw nw q; omega
      · omega
    exact uBAw34 en dl dt (V := V) (W := W) rfl rfl dn vn wn (by omega) (by omega) big
      (by omega) (by omega) (by omega) lt (by omega) (by omega) (by omega)
      da db dd dg' dh' pa pb pj pk pm pn pc' pd pg' ph' pu' pt ll tt rv rw0
  · right
    obtain ⟨hz, gn, q⟩ := low32 η he cop dK dA dB dJ V W pv pw (by omega)
    rw [<- eh] at hz; rw [<- eg] at gn
    have D : b * (h + B) - (g + A) ≠ 0 := by rw [hz, mul_zero, zero_sub]; exact neg_ne_zero.mpr gn
    refine ⟨by omega, ?_⟩
    exact uAz6 (v := V.natDegree - e.natDegree) en dl dt (V := V) (W := W) (by omega)
      (by omega) (by omega) (by omega) bn D da db dd dg' dh' dj pa pb pj pk pc' pd pg' ph' pu' ll rv rw0
end
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end UnitNarrow62Tall
section UnitNarrow62Sixteen
section EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]
noncomputable section
private def uAVq {K : Type} [Field K] (h w₀ w₁ w₂ w₃ w₄ w₅ : K) :=
 ((((w₀^2+h^2*w₁)^2+h^6*w₂)^2+h^14*w₃)^2+h^30*w₄)^2+h^62*w₅
private def at16 (i:ℕ) :=
 cob62^2 * atIndex coW62 i + cob62*(cog62+cob62*coh62)*atIndex coV62 i
private theorem uBUb :
 uAVq cog62 (at16 0) (at16 1) (at16 2) (at16 3) (at16 4) (at16 5) ≠ 0 := by decide +kernel
private theorem uD0t (h x₀ x₁ x₂ x₃ x₄ : F) :
 uAVq h (h*x₀) (x₀^2+h*x₁) (x₁^2+h*x₂) (x₂^2+h*x₃) (x₃^2+h*x₄) (x₄^2)=0 := by
 unfold uAVq
 have h1 : (h*x₀)^2+h^2*(x₀^2+h*x₁)=h^3*x₁ := by
  rw [mul_pow,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have h2 : (h^3*x₁)^2+h^6*(x₁^2+h*x₂)=h^7*x₂ := by
  rw [mul_pow,<-pow_mul,show 3*2=6 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have h3 : (h^7*x₂)^2+h^14*(x₂^2+h*x₃)=h^15*x₃ := by
  rw [mul_pow,<-pow_mul,show 7*2=14 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have h4 : (h^15*x₃)^2+h^30*(x₃^2+h*x₄)=h^31*x₄ := by
  rw [mul_pow,<-pow_mul,show 15*2=30 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 rw [h1,h2,h3,h4,mul_pow,<-pow_mul,show 31*2=62 by decide,CharTwo.add_self_eq_zero]
private theorem uCb3 (η : BF64 →+* F) (A : F[X]) (da : A.natDegree<=16)
    {H:F[X]} (eq:C (η cob62)*H=C (η cog62)) :
 0 < (linear η coW62-(H-C (η coh62))*linear η coV62+A^2-H*A).natDegree := by
 by_contra! lo
 let auxA:=C (η cob62)*A
 have dz:auxA.natDegree<=16:=(natDegree_C_mul_le _ _).trans da
 have k:=natDegree_mul_le (p:=(C (η cob62))^2)
   (q:=linear η coW62-(H-C (η coh62))*linear η coV62+A^2-H*A)
 rw[natDegree_pow,natDegree_C] at k
 have v:(C (η cob62))^2*(linear η coW62-(H-C (η coh62))*linear η coV62+A^2-H*A)=
    C (η (cob62^2))*linear η coW62+C (η (cob62*(cog62+cob62*coh62)))*linear η coV62+auxA^2+C (η cog62)*auxA := by
   simp only[auxA,sub_eq_add_neg,CharTwo.neg_eq,map_pow,map_mul,map_add]
   rw[<-eq]
   ring
 rw[v] at k
 have step (n : ℕ) : η (at16 n) = (auxA^2).coeff (2^n) + η cog62*auxA.coeff (2^n) := by
  have hi := coeff_eq_zero_of_natDegree_lt (n:=2^n) (k.trans_lt (by have := (show 0 < (2:ℕ)^n by positivity);omega))
  rw [coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,uek,uek] at hi
  rw [at16,map_add,map_mul,map_mul]
  rw[add_assoc] at hi
  exact (eq_neg_of_add_eq_zero_left hi).trans (CharTwo.neg_eq _)
 have no := (map_ne_zero η).mpr uBUb
 simp only [uAVq,map_add,map_mul,map_pow,step,uAry] at no
 apply no
 norm_num [coeff_eq_zero_of_natDegree_lt (dz.trans_lt (show 16<32 by decide))]
 exact uD0t _ _ _ _ _ _
theorem uBkm (η : BF64 →+* F) {e p:F[X]} (he : 0<e.natDegree)
    (dp : p.natDegree <= e.natDegree+16) {H:F[X]} (eq:C (η cob62)*H=C (η cog62)) :
 2*e.natDegree < (e^2*linear η coW62+p^2-C (η coh62)*p*e-(H-C (η coh62))*(e*linear η coV62+p)*e).natDegree := by
 obtain ⟨A,B,bl,ef⟩ := uASy e p he
 have en : e≠0 := by intro z;rw [z,natDegree_zero] at he;omega
 have da := uBCZ A B e p _ en dp bl.le ef
 have o := uCb3 η A da eq
 have nz : linear η coW62-(H-C (η coh62))*linear η coV62+A^2-H*A ≠0 := by
  intro z;rw [z,natDegree_zero] at o;omega
 have h := natDegree_mul (pow_ne_zero 2 en) nz
 rw [natDegree_pow] at h
 have b0:η cob62≠0:=(map_ne_zero η).mpr (by decide +kernel)
 have d:=congrArg natDegree eq
 rw[natDegree_C_mul b0,natDegree_C] at d
 have t : (B^2-H*B*e).natDegree<=2*e.natDegree := by
   apply (natDegree_sub_le _ _).trans
   rw [natDegree_pow]
   exact max_le (by omega) (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
 have eq' : e^2*linear η coW62+p^2-C (η coh62)*p*e-(H-C (η coh62))*(e*linear η coV62+p)*e=
   e^2*(linear η coW62-(H-C (η coh62))*linear η coV62+A^2-H*A)+(B^2-H*B*e) := by
  rw [<- ef,add_pow_char _ _ 2];ring
 rw [eq',natDegree_add_eq_left_of_natDegree_lt (by omega)]
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7500
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw uoI
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]
noncomputable section
private theorem low16 (η:BF64 →+* F) {e p B J:F[X]}
    (he:0<e.natDegree) (cop:IsCoprime p e)
    (b:B.natDegree=0) (j:J.natDegree=0)
    (V W:F[X]) (v:V=e*linear η coV62+p)
    (w:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-B*(V*e)-J*e^2) :
    e.natDegree<=W.natDegree := by
  by_contra! low
  obtain ⟨U,R,rl,eq⟩:=uASy e p he
  have en:e≠0:=by intro z;rw[z,natDegree_zero] at he;omega
  have rn:R≠0:=by
    intro z
    have nd:e∣p:=⟨U,by rw[<-eq,z,zero_add]⟩
    have uni:=cop.isUnit_of_dvd' nd (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit uni
    omega
  let H:=C (η coh62)+B
  let P:=linear η coW62+U^2-C (η coh62)*U-B*(linear η coV62+U)-J
  have id:W=e^2*P+(R^2-H*R*e):=by
    rw[w,v,<-eq,add_pow_char _ _ 2];unfold H P;ring
  have dh:H.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le b.le))
  have dv:(R^2-H*R*e).natDegree<2*e.natDegree:=by
    have dn:=(natDegree_mul_le (p:=H*R) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw [natDegree_pow]
    omega
  have pz:P=0:=by
    by_contra hp
    have d:=natDegree_mul (pow_ne_zero 2 en) hp
    rw[natDegree_pow] at d
    rw[id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at low
    omega
  have hz:H=0:=by
    by_contra hn
    have d:=natDegree_mul (mul_ne_zero hn rn) en
    rw[natDegree_mul hn rn,dh] at d
    have:=natDegree_pow R 2
    rw[id,pz,mul_zero,zero_add,natDegree_sub_eq_right_of_natDegree_lt (by omega)] at low
    omega
  have eb:B=C (η coh62):=by
    rw [eq_neg_of_add_eq_zero_right hz,CharTwo.neg_eq]
  have q:linear η coW62+C (η coh62)*linear η coV62+0*linear η coT62+J+U^2=0:=by
    unfold P at pz
    rw[eb] at pz
    simp only[sub_eq_add_neg,CharTwo.neg_eq] at pz
    linear_combination pz-C (η coh62)*U*CharTwo.two_eq_zero (R:=F[X])
  have ds : (U^2).derivative=0 := by
    rw [pow_two,derivative_mul,mul_comm U,CharTwo.add_self_eq_zero]
  have de := congrArg derivative q
  rw [derivative_add,ds,add_zero,derivative_add,eq_C_of_natDegree_eq_zero j,
    derivative_C,add_zero,map_zero] at de
  apply uBNv η 0 natDegree_zero _ de
  rw [add_zero,<-map_mul,<-map_mul,<-map_sub,<-map_sub]
  exact C_ne_zero.mpr ((map_ne_zero η).mpr (by rw [CharTwo.sub_eq_add];decide +kernel))
theorem uDPm75 [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0) (cop:IsCoprime p e)
    (lo:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))
    (gap:p.natDegree=e.natDegree+16) :
    uvA.Independent e (e*linear η high6+p) (linear η low6) \/
      (12288<=256*p.natDegree /\ uvA.u56 e (e*linear η high6+p) (linear η low6)):=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=uASq η
  let L:=linear η low6
  let R:=e*linear η high6+p
  have dl:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2
  have dj:j.natDegree=0:=by rw[ej,natDegree_C]
  have he:0<e.natDegree:=by omega
  have wt:=pow_ne_zero 2 en
  have e2:=natDegree_pow e 2
  let V:=e*V₀+p
  have nz : V₀≠0 := by intro z;rw [z,natDegree_zero] at dv0;omega
  have dv : V.natDegree=e.natDegree+32 := by
    have k:=natDegree_mul en nz
    unfold V
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]
    omega
  have vn:V≠0:=by intro z;rw[z,natDegree_zero] at dv;omega
  let W₁:=e^2*W₀+p^2-h*p*e
  have ds:W₁.natDegree<=2*e.natDegree+32:=by
    unfold W₁
    have:=natDegree_pow p 2
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  have dve:=natDegree_mul vn en
  obtain ⟨B,J,dB,dJ,lw,ne,nu⟩:=uAt5 W₁ (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=W₁-B*(V*e)-J*e^2
  have nw:W.natDegree<=2*e.natDegree+32:=lw.trans ds
  change W.natDegree≠(V*e).natDegree at ne
  change W.natDegree≠(e^2).natDegree at nu
  have pv:V=e*linear η coV62+p:=by rw[<-eV]
  have pw:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-B*(V*e)-J*e^2:=by
    rw[<-eW,<-eh]
  have low:=low16 η he cop dB dJ V W pv pw
  have wn:W≠0:=by intro wz;rw[wz,natDegree_zero] at low;omega
  have rv:R=V+(a*L+b*T+c)*e:=by
    unfold V L R
    rw[rr]
    ring
  have rw0:R^2=W+(h+B)*(V*e)+(d*L+g*T+(u+J))*e^2:=by
    unfold W W₁ V L R
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have ph':udn (h+B):=u2Q ph (u6g dB)
  have pu':udn (u+J):=u2Q pu (u6g dJ)
  have dh':(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  by_cases big:2*e.natDegree<W.natDegree+32
  · left
    exact uBAw en dl dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) big
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      an bn da db dd dg dh' pa pb pj pk pm pn pc pd pg ph' pu' pt ll tt rv rw0
  right
  have D:b*(h+B)-g≠0:=by
    intro z
    have eq:=sub_eq_zero.mp z
    rw[eb,eg] at eq
    have big':=uBkm η he gap.le eq
    have eq' : e^2*linear η coW62+p^2-C (η coh62)*p*e-((h+B)-C (η coh62))*(e*linear η coV62+p)*e =
        W+J*e^2 := by rw[<-eh,pw,pv,<-eh];ring
    rw [eq'] at big'
    have t:(W+J*e^2).natDegree<=2*e.natDegree:=
      (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
    omega
  refine ⟨by omega,?_⟩
  exact uAz6 en dl dt dv (W:=W) (by omega) (by decide) (by decide)
    bn D da db dd dg dh' dj pa pb pj pk pc pd pg ph' pu' ll rv rw0
theorem uDPm [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0) (cop:IsCoprime p e)
    (lo:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))
    (_hi:max e.natDegree p.natDegree <= 55) (gap:p.natDegree=e.natDegree+16) :
    uvA.Independent e (e*linear η high6+p) (linear η low6) \/
      (12288<=256*p.natDegree /\ uvA.u56 e (e*linear η high6+p) (linear η low6)):=
  uDPm75 η en cop lo gap
theorem uDPm76_34 [IsAlgClosed F] (η : BF64 →+* F) {e p : F[X]} (en : e ≠ 0) (cop : IsCoprime p e)
    (he : 0 < e.natDegree) (gap : p.natDegree = e.natDegree + 16) :
    uvA.Independent34 e (e * linear η high6 + p) (linear η low6) \/
      (12288 <= 256 * p.natDegree /\ uvA.u56 e (e * linear η high6 + p) (linear η low6)) := by
  obtain ⟨T, V₀, W₀, N, a, b, j, k, m, n, c, d, g, h, u, t,
    dt, dv0, dw0, dn, an, bn, Dn, da, db, dd, dg, dh, pa, pb, pj, pk, pm, pn, pc, pd, pg, ph, pu, pt,
    ll, tt, rr, ss, eT, eV, eW, eN, ea, eb, ej, ek, em, en0, ec, ed, eg, eh, eu, et⟩ := uASq η
  let L := linear η low6; let R := e * linear η high6 + p
  have dl : L.natDegree = 128 := udv η low6 7 ujt.1 ujt.2
  have dj : j.natDegree = 0 := by rw [ej, natDegree_C]
  have wt := pow_ne_zero 2 en
  have e2 := natDegree_pow e 2
  let V := e * V₀ + p
  have nz : V₀ ≠ 0 := by intro z; rw [z, natDegree_zero] at dv0; omega
  have dv : V.natDegree = e.natDegree + 32 := by
    have k := natDegree_mul en nz; unfold V
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]; omega
  have vn : V ≠ 0 := by intro z; rw [z, natDegree_zero] at dv; omega
  let W₁ := e ^ 2 * W₀ + p ^ 2 - h * p * e
  have ds : W₁.natDegree <= 2 * e.natDegree + 32 := by
    unfold W₁; have := natDegree_pow p 2
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  have dve := natDegree_mul vn en
  obtain ⟨B, J, dB, dJ, lw, ne, nu⟩ := uAt5 W₁ (V * e) (e ^ 2) (by omega) (by omega) (by omega)
  let W := W₁ - B * (V * e) - J * e ^ 2
  have nw : W.natDegree <= 2 * e.natDegree + 32 := lw.trans ds
  change W.natDegree ≠ (V * e).natDegree at ne
  change W.natDegree ≠ (e ^ 2).natDegree at nu
  have pv : V = e * linear η coV62 + p := by rw [<- eV]
  have pw : W = e ^ 2 * linear η coW62 + p ^ 2 - C (η coh62) * p * e - B * (V * e) - J * e ^ 2 := by
    rw [<- eW, <- eh]
  have low := low16 η he cop dB dJ V W pv pw
  have wn : W ≠ 0 := by intro wz; rw [wz, natDegree_zero] at low; omega
  have rv : R = V + (a * L + b * T + c) * e := by unfold V L R; rw [rr]; ring
  have rw0 : R ^ 2 = W + (h + B) * (V * e) + (d * L + g * T + (u + J)) * e ^ 2 := by
    unfold W W₁ V L R; rw [add_pow_char _ _ 2, mul_pow, ss]; ring
  have ph' : udn (h + B) := u2Q ph (u6g dB)
  have pu' : udn (u + J) := u2Q pu (u6g dJ)
  have dh' : (h + B).natDegree = 0 := Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  by_cases big : 2 * e.natDegree < W.natDegree + 32
  · left
    exact uBAw34 en dl dt (V := V) (W := W) rfl rfl dn vn wn (by omega) (by omega) big
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      da db dd dg dh' pa pb pj pk pm pn pc pd pg ph' pu' pt ll tt rv rw0
  · right
    have D : b * (h + B) - g ≠ 0 := by
      intro z
      have eq := sub_eq_zero.mp z
      rw [eb, eg] at eq
      have big' := uBkm η he gap.le eq
      have eq' : e ^ 2 * linear η coW62 + p ^ 2 - C (η coh62) * p * e -
          ((h + B) - C (η coh62)) * (e * linear η coV62 + p) * e = W + J * e ^ 2 := by
        rw [<- eh, pw, pv, <- eh]; ring
      rw [eq'] at big'
      have t : (W + J * e ^ 2).natDegree <= 2 * e.natDegree :=
        (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
      omega
    refine ⟨by omega, ?_⟩
    exact uAz6 en dl dt dv (W := W) (by omega) (by decide) (by decide)
      bn D da db dd dg dh' dj pa pb pj pk pc pd pg ph' pu' ll rv rw0
end
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end UnitNarrow62Sixteen
section UnitNarrow62Zero
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw uoI
open scoped BigOperators Classical
noncomputable section
private def z0Ar : BF64 := elt 0x15d6205873e94108
private def z0Dr : BF64 := elt 0x15cf0978b6a32bd1
private def z0Jr : BF64 := elt 0xe901469433e8e879
private def z0T6inv : BF64 := elt 0x477582ba919d4303
private theorem z0Ar_pow : z0Ar ^ 256 = coa62 := by decide +kernel
private theorem z0Dr_pow : z0Dr ^ 256 = cod62 := by decide +kernel
private theorem z0Jr_pow : z0Jr ^ 256 = coj62 := by decide +kernel
private theorem z0T6_mul : z0T6inv * atIndex coT62 6 = 1 := by decide +kernel
private noncomputable abbrev P3 := List (ℕ × ℕ × ℕ × BF64)
private def p3Eval {F : Type} [Field F] [CharP F 2] (η : BF64 →+* F) (vx vy vz : F) (p : P3) : F :=
  (p.map fun t => η t.2.2.2 * vx ^ t.1 * vy ^ t.2.1 * vz ^ t.2.2.1).sum
private def p3Mul (p q : P3) : P3 :=
  p.flatMap fun a => q.map fun b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 * b.2.2.2)
private def p3Coeff (p : P3) (i j k : ℕ) : BF64 :=
  (p.filter fun t => t.1 == i && t.2.1 == j && t.2.2.1 == k).foldl (fun acc t => acc + t.2.2.2) 0
private def p3AllMonoms : List (ℕ × ℕ × ℕ) :=
  (List.range 5).flatMap fun i =>
    (List.range (5 - i)).flatMap fun j =>
      (List.range (5 - i - j)).map fun k => (i, j, k)
private def p3Norm (p : P3) : List BF64 :=
  p3AllMonoms.map fun m => p3Coeff p m.1 m.2.1 m.2.2
private theorem p3Eval_append {F : Type} [Field F] [CharP F 2] (η : BF64 →+* F) (vx vy vz : F) (p q : P3) :
    p3Eval η vx vy vz (p ++ q) = p3Eval η vx vy vz p + p3Eval η vx vy vz q := by
  simp [p3Eval]
private theorem p3Eval_map_mul {F : Type} [Field F] [CharP F 2] (η : BF64 →+* F) (vx vy vz : F)
    (a : ℕ × ℕ × ℕ × BF64) (q : P3) :
    p3Eval η vx vy vz (q.map fun b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 * b.2.2.2)) =
    (η a.2.2.2 * vx ^ a.1 * vy ^ a.2.1 * vz ^ a.2.2.1) * p3Eval η vx vy vz q := by
  induction q with
  | nil => simp [p3Eval]
  | cons b qs ihq =>
    simp only [p3Eval, List.map_cons, List.sum_cons, mul_add] at ihq ⊢
    rw [ihq]; congr 1
    rw [map_mul, pow_add, pow_add, pow_add]; ring
private theorem p3Eval_mul {F : Type} [Field F] [CharP F 2] (η : BF64 →+* F) (vx vy vz : F) (p q : P3) :
    p3Eval η vx vy vz (p3Mul p q) = p3Eval η vx vy vz p * p3Eval η vx vy vz q := by
  induction p with
  | nil => simp [p3Mul, p3Eval]
  | cons a ps ih =>
    change p3Eval η vx vy vz ((q.map fun b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 * b.2.2.2)) ++ p3Mul ps q) = _
    rw [p3Eval_append, p3Eval_map_mul, ih]
    simp only [p3Eval, List.map_cons, List.sum_cons, add_mul]
private theorem foldl_add_map {F : Type} [Field F] (η : BF64 →+* F) (l : P3) (acc : BF64) :
    η (l.foldl (fun a t => a + t.2.2.2) acc) = η acc + (l.map fun t => η t.2.2.2).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, map_add]; ring
private theorem p3Eval_eq_norm_sum {F : Type} [Field F] [CharP F 2] (η : BF64 →+* F) (vx vy vz : F)
    (p : P3) (hdeg : ∀ t ∈ p, t.1 + t.2.1 + t.2.2.1 <= 4) :
    p3Eval η vx vy vz p = (p3AllMonoms.map fun m => η (p3Coeff p m.1 m.2.1 m.2.2) * vx ^ m.1 * vy ^ m.2.1 * vz ^ m.2.2).sum := by
  have hnodup : p3AllMonoms.Nodup := by decide +kernel
  have hmap_add : ∀ (l : List (ℕ × ℕ × ℕ)) (f g : ℕ × ℕ × ℕ -> F),
      (l.map fun m => f m + g m).sum = (l.map f).sum + (l.map g).sum := by
    intro l f g; induction l with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hzero : ∀ l : List (ℕ × ℕ × ℕ), (l.map fun _ => (0 : F)).sum = 0 := by
    intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]
  induction p with
  | nil =>
    have hz : ∀ m ∈ p3AllMonoms, η (p3Coeff [] m.1 m.2.1 m.2.2) * vx ^ m.1 * vy ^ m.2.1 * vz ^ m.2.2 = 0 := by
      intro m _; simp [p3Coeff]
    rw [p3Eval, List.map_nil, List.sum_nil, List.map_congr_left hz, hzero]
  | cons t ts ih =>
    have ht := hdeg t (List.mem_cons_self ..)
    have hts : ∀ u ∈ ts, u.1 + u.2.1 + u.2.2.1 <= 4 := fun u hu => hdeg u (List.mem_cons_of_mem _ hu)
    rw [p3Eval, List.map_cons, List.sum_cons, <- p3Eval, ih hts]
    have hcoeff (m : ℕ × ℕ × ℕ) :
        η (p3Coeff (t :: ts) m.1 m.2.1 m.2.2) * vx ^ m.1 * vy ^ m.2.1 * vz ^ m.2.2 =
        (if t.1 == m.1 && t.2.1 == m.2.1 && t.2.2.1 == m.2.2 then η t.2.2.2 * vx ^ t.1 * vy ^ t.2.1 * vz ^ t.2.2.1 else 0) +
        η (p3Coeff ts m.1 m.2.1 m.2.2) * vx ^ m.1 * vy ^ m.2.1 * vz ^ m.2.2 := by
      unfold p3Coeff
      rw [List.filter_cons]
      split_ifs with hc
      · rw [List.foldl_cons, zero_add, foldl_add_map, foldl_add_map, map_zero, zero_add]
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨⟨h1, h2⟩, h3⟩; rw [h1, h2, h3]; ring
      · rw [zero_add]
    rw [List.map_congr_left (fun m _ => hcoeff m), hmap_add]; congr 1
    let f : ℕ × ℕ × ℕ -> F := fun m => if t.1 == m.1 && t.2.1 == m.2.1 && t.2.2.1 == m.2.2 then η t.2.2.2 * vx ^ t.1 * vy ^ t.2.1 * vz ^ t.2.2.1 else 0
    have hmem : (t.1, t.2.1, t.2.2.1) ∈ p3AllMonoms := by
      simp only [p3AllMonoms, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨t.1, by omega, t.2.1, by omega, t.2.2.1, by omega, rfl⟩
    have hsum_one : ∀ l : List (ℕ × ℕ × ℕ), l.Nodup -> (t.1, t.2.1, t.2.2.1) ∈ l ->
        (l.map f).sum = η t.2.2.2 * vx ^ t.1 * vy ^ t.2.1 * vz ^ t.2.2.1 := by
      intro l hl hm
      induction l with
      | nil => cases hm
      | cons a as iha =>
        rw [List.nodup_cons] at hl
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hm with rfl | hma
        · have hz : ∀ b ∈ as, f b = 0 := fun b hb => by
            simp only [f]; split_ifs with hc
            · simp only [Bool.and_eq_true, beq_iff_eq] at hc
              exfalso; apply hl.1; rcases b with ⟨b1, b2, b3⟩; rcases hc with ⟨⟨rfl, rfl⟩, rfl⟩; exact hb
            · rfl
          have h0 : (as.map f).sum = 0 := by rw [List.map_congr_left hz, hzero]
          rw [h0, add_zero]; simp [f]
        · have ha0 : f a = 0 := by
            simp only [f]; split_ifs with hc
            · simp only [Bool.and_eq_true, beq_iff_eq] at hc
              exfalso; apply hl.1; rcases a with ⟨a1, a2, a3⟩; rcases hc with ⟨⟨rfl, rfl⟩, rfl⟩; exact hma
            · rfl
          rw [ha0, zero_add, iha hl.2 hma]
    exact (hsum_one p3AllMonoms hnodup hmem).symm
private theorem p3Eval_eq_of_norm {F : Type} [Field F] [CharP F 2] (η : BF64 →+* F) (vx vy vz : F)
    (p q : P3) (hp : ∀ t ∈ p, t.1 + t.2.1 + t.2.2.1 <= 4) (hq : ∀ t ∈ q, t.1 + t.2.1 + t.2.2.1 <= 4)
    (heq : p3Norm p = p3Norm q) : p3Eval η vx vy vz p = p3Eval η vx vy vz q := by
  rw [p3Eval_eq_norm_sum η vx vy vz p hp, p3Eval_eq_norm_sum η vx vy vz q hq]
  have h1 : ∀ (l : List (ℕ × ℕ × ℕ)) (f1 f2 : ℕ × ℕ × ℕ -> BF64), l.map f1 = l.map f2 ->
      (l.map fun m => η (f1 m) * vx ^ m.1 * vy ^ m.2.1 * vz ^ m.2.2).sum =
      (l.map fun m => η (f2 m) * vx ^ m.1 * vy ^ m.2.1 * vz ^ m.2.2).sum := by
    intro l f1 f2 h
    induction l with
    | nil => rfl
    | cons a as iha =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.map_cons, List.sum_cons, h.1, iha h.2]
  exact h1 p3AllMonoms _ _ heq
private def z0BetaP : P3 := [(0, 0, 0, z0Dr), (1, 0, 0, z0Jr), (0, 0, 1, z0Ar)]
private def z0DP : P3 := [(0, 0, 0, z0Dr), (1, 0, 0, z0Jr), (0, 1, 0, 1), (0, 0, 1, z0Ar)]
private def z0RP (k : ℕ) : P3 :=
  [(0, 0, 0, atIndex cou62 k + z0T6inv * atIndex coT62 k),
   (1, 0, 0, atIndex coW62 k + coh62 * atIndex coV62 k + (if k = 0 then atIndex cok62 0 else 0)),
   (0, 1, 0, atIndex coV62 k),
   (0, 0, 1, atIndex coc62 k)]
private def z0L0P : P3 := [(0, 0, 0, atIndex cou62 0), (1, 0, 0, atIndex cok62 0), (0, 0, 1, atIndex coc62 0)]
private def z0Eq0P : P3 := p3Mul z0BetaP (z0RP 0) ++ p3Mul z0L0P z0DP
private def z0Eq6P : P3 := p3Mul [(1, 0, 0, 1)] (p3Mul (z0RP 5) (z0RP 5)) ++ p3Mul z0DP z0DP
private def z0EqKP (k : ℕ) : P3 :=
  p3Mul [(1, 0, 0, 1)] (p3Mul (z0RP (k - 1)) (z0RP (k - 1))) ++
  p3Mul (p3Mul z0BetaP z0DP) (z0RP k) ++
  p3Mul (p3Mul z0DP z0DP) [(0, 0, 0, atIndex cou62 k), (0, 0, 1, atIndex coc62 k)]
private def z0C1_1 : BF64 := elt 0x39c79b59c81afd83
private def z0C1_2 : BF64 := elt 0x69a9e9a45273bfba
private def z0C1_3 : BF64 := elt 0xb1750832f7222001
private def z0C1_4 : BF64 := elt 0x2ce72132362b31e0
private def z0Case1LHS : P3 :=
  p3Mul [(0, 0, 0, z0C1_1)] (z0RP 1) ++ p3Mul [(0, 0, 0, z0C1_2)] (z0RP 2) ++
  p3Mul [(0, 0, 0, z0C1_3)] (z0RP 3) ++ p3Mul [(0, 0, 0, z0C1_4)] (z0RP 4)
private theorem z0Case1_norm : p3Norm z0Case1LHS = p3Norm [(0, 0, 0, 1)] := by decide +kernel
private theorem z0Case1_deg : ∀ t ∈ z0Case1LHS, t.1 + t.2.1 + t.2.2.1 <= 4 := by decide +kernel
private def z0M0 : P3 := [(0, 0, 0, elt 0x2430251a69c9329e), (0, 0, 1, elt 0xfd56166e969a780), (0, 0, 2, elt 0xd130625b0b98bb10), (0, 1, 0, elt 0x3244459192cc310b), (0, 1, 1, elt 0xd65b5995b07ad1d0), (0, 2, 0, elt 0x5751eb0bcddb36d0), (1, 0, 0, elt 0x5fcb5dc0d623461e), (1, 0, 1, elt 0x5110b0154dbfa078), (1, 1, 0, elt 0x5866ca8e153a4b9c), (2, 0, 0, elt 0xc34b9a601211d948)]
private def z0M1 : P3 := [(0, 0, 0, elt 0xad1e9fa4d4d2a2d8), (0, 0, 1, elt 0x3c8550917d168275), (0, 1, 0, elt 0xa3d6c624409588e8), (1, 0, 0, elt 0xd1376f0b94a9fb86)]
private def z0M2 : P3 := [(0, 0, 0, elt 0xdb0562345a76a7c2), (0, 0, 1, elt 0xfba93f700af13b25), (0, 1, 0, elt 0xafd7671e39376f67), (1, 0, 0, elt 0xf164f895258182f1)]
private def z0M3 : P3 := [(0, 0, 0, elt 0x42d038cc79368598), (0, 0, 1, elt 0xc747df6505b623ce), (0, 1, 0, elt 0x60a1ba992f0d1c3f), (1, 0, 0, elt 0x7a132f677ad4cb22)]
private def z0M4 : P3 := [(0, 0, 0, elt 0x9a4582c03a9e2524), (0, 0, 1, elt 0xa32ce6fc5687fe52), (0, 1, 0, elt 0x708a54f499e0105d), (1, 0, 0, elt 0xd0c680220351b54c)]
private def z0M6 : P3 := [(0, 0, 0, elt 0xfcc094418123fcbd), (0, 0, 1, elt 0xf5d1535d26b6253f), (0, 1, 0, elt 0xb6d8bdbebc6dfa25), (1, 0, 0, elt 0x43a9ba205374f322)]
private def z0Case2LHS : P3 :=
  p3Mul z0M0 z0Eq0P ++ p3Mul z0M1 (z0EqKP 1) ++ p3Mul z0M2 (z0EqKP 2) ++
  p3Mul z0M3 (z0EqKP 3) ++ p3Mul z0M4 (z0EqKP 4) ++ p3Mul z0M6 z0Eq6P
private def p3MulF (p q:P3):P3:=
  p.flatMap fun a => q.map fun b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, FastBF64.fastMul a.2.2.2 b.2.2.2)
private theorem p3Mul_eq (p q:P3):p3Mul p q = p3MulF p q:=by simp only [p3Mul,p3MulF,FastBF64.fastMul_eq]
private theorem z0Case2_norm : p3Norm z0Case2LHS = p3Norm (p3Mul z0DP z0DP) := by
  simp only [z0Case2LHS,z0EqKP,z0Eq0P,z0Eq6P,z0RP,p3Mul_eq,← FastBF64.fastMul_eq]
  decide +kernel
private theorem z0Case2_deg : ∀ t ∈ z0Case2LHS, t.1 + t.2.1 + t.2.2.1 <= 4 := by decide +kernel
private theorem z0Dsq_deg : ∀ t ∈ p3Mul z0DP z0DP, t.1 + t.2.1 + t.2.2.1 <= 4 := by decide +kernel
private theorem z0_no_WQ {F : Type} [Field F] [CharP F 2] (η : BF64 →+* F)
    (A γ a_r g_r : F) (q : F[X]) (dq : q.natDegree = 32)
    (ha_r : a_r ^ 256 = η cog62 + A + γ * η cob62)
    (hg_r : g_r ^ 256 = γ)
    (hw : ∀ k, k <= 6 -> (q ^ 2 + C γ * q + linear η coW62 + C (γ + η coh62) * linear η coV62 + C A * linear η coT62).coeff (2 ^ k) = 0)
    (hq : ∀ k, k <= 6 -> (C a_r * q ^ 2 + C (η z0Dr + g_r * η z0Ar + a_r * η z0Jr) * q +
      linear η cou62 + C g_r * linear η coc62 + C a_r * linear η cok62).coeff (2 ^ k) = 0) : False := by
  let b_r := η z0Dr + g_r * η z0Ar + a_r * η z0Jr
  let vx := a_r
  let vy := a_r * γ
  let vz := g_r
  let D := vy + b_r
  have hlin (xs : List BF64) (k : ℕ) : (linear η xs).coeff (2 ^ k) = η (atIndex xs k) := uek η xs k
  have hsq (k : ℕ) : (q ^ 2).coeff (2 ^ (k + 1)) = (q.coeff (2 ^ k)) ^ 2 := by
    rw [uAry, if_pos ⟨2 ^ k, by ring⟩, show 2 ^ (k + 1) / 2 = 2 ^ k by rw [pow_succ]; omega]
  have hsq0 : (q ^ 2).coeff (2 ^ 0) = 0 := by rw [uAry]; simp
  have hq6 : q.coeff (2 ^ 6) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have ht6 : η z0T6inv * η (atIndex coT62 6) = 1 := by rw [<- map_mul, z0T6_mul, map_one]
  have hk6_w := hw 6 (by decide)
  have hk6_q := hq 6 (by decide)
  simp only [coeff_add, coeff_C_mul, hlin, hsq, hq6, mul_zero, add_zero] at hk6_w hk6_q
  have hw60 : atIndex coW62 6 = 0 := by decide +kernel
  have hv60 : atIndex coV62 6 = 0 := by decide +kernel
  have hu61 : atIndex cou62 6 = 1 := by decide +kernel
  have hc60 : atIndex coc62 6 = 0 := by decide +kernel
  have hk60 : atIndex cok62 6 = 0 := by decide +kernel
  simp only [hw60, hv60, map_zero, mul_zero, add_zero, zero_add] at hk6_w
  simp only [hu61, hc60, hk60, map_one, map_zero, mul_zero, add_zero, zero_add] at hk6_q
  have haA : a_r * A = η z0T6inv := by
    have h1 : a_r * (q.coeff (2 ^ 5)) ^ 2 = 1 := by
      have := CharTwo.add_eq_zero.mp hk6_q; exact this
    have h2 : (q.coeff (2 ^ 5)) ^ 2 = A * η (atIndex coT62 6) := CharTwo.add_eq_zero.mp hk6_w
    rw [h2] at h1
    calc a_r * A = a_r * A * (η z0T6inv * η (atIndex coT62 6)) := by rw [ht6, mul_one]
      _ = (a_r * (A * η (atIndex coT62 6))) * η z0T6inv := by ring
      _ = 1 * η z0T6inv := by rw [h1]
      _ = η z0T6inv := one_mul _
  have hR (k : ℕ) (hk : k <= 5) : D * q.coeff (2 ^ k) = p3Eval η vx vy vz (z0RP k) := by
    have w_k := hw k (by omega)
    have q_k := hq k (by omega)
    have hkok : (if k = 0 then atIndex cok62 0 else 0) = atIndex cok62 k := by
      interval_cases k <;> decide +kernel
    simp only [z0RP, p3Eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      pow_zero, pow_one, mul_one, add_zero, map_add, map_mul, hkok]
    change (a_r * γ + b_r) * q.coeff (2 ^ k) = _
    have comb : a_r * (q ^ 2 + C γ * q + linear η coW62 + C (γ + η coh62) * linear η coV62 + C A * linear η coT62).coeff (2 ^ k) +
        (C a_r * q ^ 2 + C b_r * q + linear η cou62 + C g_r * linear η coc62 + C a_r * linear η cok62).coeff (2 ^ k) = 0 := by
      rw [w_k, q_k, mul_zero, add_zero]
    simp only [coeff_add, coeff_C_mul, hlin] at comb
    have hcomb2 : (a_r * γ + b_r) * q.coeff (2 ^ k) +
        ((η (atIndex cou62 k) + η z0T6inv * η (atIndex coT62 k)) +
         (η (atIndex coW62 k) + η coh62 * η (atIndex coV62 k) + η (atIndex cok62 k)) * vx +
         η (atIndex coV62 k) * vy + η (atIndex coc62 k) * vz) = 0 := by
      dsimp only [vx, vy, vz]
      have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
      linear_combination comb - a_r * (q ^ 2).coeff (2 ^ k) * h2 - η (atIndex coT62 k) * haA
    have hcomb3 : (a_r * γ + b_r) * q.coeff (2 ^ k) =
        ((η (atIndex cou62 k) + η z0T6inv * η (atIndex coT62 k)) +
         (η (atIndex coW62 k) + η coh62 * η (atIndex coV62 k) + η (atIndex cok62 k)) * vx +
         η (atIndex coV62 k) * vy + η (atIndex coc62 k) * vz) := CharTwo.add_eq_zero.mp hcomb2
    rw [hcomb3]; ring
  by_cases hD : D = 0
  · have hr1 : p3Eval η vx vy vz (z0RP 1) = 0 := by rw [<- hR 1 (by decide), hD, zero_mul]
    have hr2 : p3Eval η vx vy vz (z0RP 2) = 0 := by rw [<- hR 2 (by decide), hD, zero_mul]
    have hr3 : p3Eval η vx vy vz (z0RP 3) = 0 := by rw [<- hR 3 (by decide), hD, zero_mul]
    have hr4 : p3Eval η vx vy vz (z0RP 4) = 0 := by rw [<- hR 4 (by decide), hD, zero_mul]
    have hev := p3Eval_eq_of_norm η vx vy vz z0Case1LHS [(0, 0, 0, 1)] z0Case1_deg (by decide) z0Case1_norm
    simp only [z0Case1LHS, p3Eval_append, p3Eval_mul, hr1, hr2, hr3, hr4, mul_zero, add_zero] at hev
    simp only [p3Eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      pow_zero, mul_one, add_zero, map_one] at hev
    exact zero_ne_one hev
  · have hbp : p3Eval η vx vy vz z0BetaP = b_r := by
      simp only [z0BetaP, p3Eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        pow_zero, pow_one, mul_one, add_zero, b_r, vx, vz]; ring
    have hdp : p3Eval η vx vy vz z0DP = D := by
      simp only [z0DP, p3Eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        pow_zero, pow_one, mul_one, add_zero, map_one, D, b_r, vx, vy, vz]; ring
    have heq0 : p3Eval η vx vy vz z0Eq0P = 0 := by
      rw [z0Eq0P, p3Eval_append, p3Eval_mul, p3Eval_mul, hbp, hdp, <- hR 0 (by decide)]
      have q0 := hq 0 (by decide)
      simp only [coeff_add, coeff_C_mul, hlin, hsq0, mul_zero, zero_add] at q0
      simp only [z0L0P, p3Eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        pow_zero, pow_one, mul_one, add_zero, vx, vz]
      linear_combination D * q0
    have heq6 : p3Eval η vx vy vz z0Eq6P = 0 := by
      rw [z0Eq6P, p3Eval_append, p3Eval_mul, p3Eval_mul, p3Eval_mul, hdp, <- hR 5 (by decide)]
      simp only [p3Eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        pow_zero, pow_one, mul_one, add_zero, map_one, one_mul, vx]
      linear_combination D ^ 2 * hk6_q
    have heqk (k : ℕ) (hk1 : 1 <= k) (hk4 : k <= 4) : p3Eval η vx vy vz (z0EqKP k) = 0 := by
      rw [z0EqKP, p3Eval_append, p3Eval_append, p3Eval_mul, p3Eval_mul, p3Eval_mul,
        p3Eval_mul, p3Eval_mul, p3Eval_mul, hbp, hdp, <- hR (k - 1) (by omega), <- hR k (by omega)]
      have qk := hq k (by omega)
      have hk_kok : atIndex cok62 k = 0 := by interval_cases k <;> decide +kernel
      have hsqk : (q ^ 2).coeff (2 ^ k) = (q.coeff (2 ^ (k - 1))) ^ 2 := by
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rw [this]
        exact hsq (k - 1)
      simp only [coeff_add, coeff_C_mul, hlin, hsqk, hk_kok, map_zero, mul_zero, add_zero] at qk
      simp only [p3Eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        pow_zero, pow_one, mul_one, add_zero, map_one, one_mul, vx, vz]
      linear_combination D ^ 2 * qk
    have hev := p3Eval_eq_of_norm η vx vy vz z0Case2LHS (p3Mul z0DP z0DP) z0Case2_deg z0Dsq_deg z0Case2_norm
    simp only [z0Case2LHS, p3Eval_append, p3Eval_mul, heq0, heq6,
      heqk 1 (by decide) (by decide), heqk 2 (by decide) (by decide),
      heqk 3 (by decide) (by decide), heqk 4 (by decide) (by decide),
      mul_zero, add_zero, hdp] at hev
    exact hD (mul_self_eq_zero.mp hev.symm)
theorem uDPm76_34_z0 {F : Type} [Field F] [CharP F 2] [IsAlgClosed F] (η : BF64 →+* F) {e p : F[X]} (en : e ≠ 0)
    (de : e.natDegree = 0) (gap : p.natDegree = 16) :
    uvA.Independent34 e (e * linear η high6 + p) (linear η low6) \/
      ∃ Q : F[X], Q ≠ 0 /\ Q.natDegree <= 64 /\
        ∀ x : F, (e * linear η high6 + p).eval x = 0 -> (e ^ 256 * linear η low6 + p ^ 256).eval x = 0 -> Q.eval x = 0 := by
  obtain ⟨T, V₀, W₀, N, a, b, j, k, m, n, c, d, g, h, u, t,
    dt, dv0, dw0, dn, an, bn, Dn, da, db, dd, dg, dh, pa, pb, pj, pk, pm, pn, pc, pd, pg, ph, pu, pt,
    ll, tt, rr, ss, eT, eV, eW, eN, ea, eb, ej, ek, em, en0, ec, ed, eg, eh, eu, et⟩ := uASq η
  let L := linear η low6; let R := e * linear η high6 + p
  have dl : L.natDegree = 128 := udv η low6 7 ujt.1 ujt.2
  have wt := pow_ne_zero 2 en
  have e2 := natDegree_pow e 2
  set c0 : F := e.coeff 0
  have he0 : e = C c0 := eq_C_of_natDegree_eq_zero de
  have hc : c0 ≠ 0 := by intro z; apply en; rw [he0, z, map_zero]
  let V := e * V₀ + p
  have nz : V₀ ≠ 0 := by intro z; rw [z, natDegree_zero] at dv0; omega
  have dv : V.natDegree = 32 := by
    have kv := natDegree_mul en nz; unfold V
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]; omega
  have vn : V ≠ 0 := by intro z; rw [z, natDegree_zero] at dv; omega
  let W₁ := e ^ 2 * W₀ + p ^ 2 - h * p * e
  have ds : W₁.natDegree <= 32 := by
    unfold W₁; have := natDegree_pow p 2
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  have dve := natDegree_mul vn en
  obtain ⟨B, dB, lw1, ne1, _⟩ := drop62 W₁ (V * e) (by omega)
  let W2 := W₁ - B * (V * e)
  let J : F[X] := C (W2.coeff 0 * (c0 ^ 2)⁻¹)
  have dJ : J.natDegree = 0 := natDegree_C _
  let W := W2 - J * e ^ 2
  have dJe2 : (J * e ^ 2).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
  have lw : W.natDegree <= W₁.natDegree := (natDegree_sub_le _ _).trans (max_le lw1 (by omega))
  have nw : W.natDegree <= 32 := lw.trans ds
  have hW0 : W.coeff 0 = 0 := by
    unfold W J; rw [coeff_sub, he0, <- C_pow, coeff_C_mul, coeff_C_zero,
      mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hc), mul_one, sub_self]
  have ne : W.natDegree ≠ (V * e).natDegree := by
    change W2.natDegree ≠ (V * e).natDegree at ne1
    by_cases h20 : W2.natDegree = 0
    · have : W.natDegree <= 0 := (natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
      omega
    · have hlt : (J * e ^ 2).natDegree < W2.natDegree := by omega
      have hweq : W.natDegree = W2.natDegree := by
        unfold W; rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_neg]; exact hlt)]
      omega
  have rv : R = V + (a * L + b * T + c) * e := by unfold V L R; rw [rr]; ring
  have rw0 : R ^ 2 = W + (h + B) * (V * e) + (d * L + g * T + (u + J)) * e ^ 2 := by
    unfold W W2 W₁ V L R; rw [add_pow_char _ _ 2, mul_pow, ss]; ring
  by_cases wn : W ≠ 0
  · left
    have ph' : udn (h + B) := u2Q ph (u6g dB)
    have pu' : udn (u + J) := u2Q pu (u6g dJ)
    have dh' : (h + B).natDegree = 0 := Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
    have hwp : 0 < W.natDegree := by
      by_contra h0; apply wn; have hv0 : W.natDegree = 0 := by omega
      rw [eq_C_of_natDegree_eq_zero hv0, hW0, map_zero]
    exact uBAw34 en dl dt (V := V) (W := W) rfl rfl dn vn wn (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      da db dd dg dh' pa pb pj pk pm pn pc pd pg ph' pu' pt ll tt rv rw0
  · push Not at wn
    right
    let q := C c0⁻¹ * p
    have dq : q.natDegree = 16 := by
      unfold q; rw [natDegree_C_mul (inv_ne_zero hc), gap]
    have hpe : p = C c0 * q := by
      unfold q; rw [<- mul_assoc, <- map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    let α := g + (h + B) * b
    let β := d + (h + B) * a + α * j
    let P256 := α * q ^ 512 + β * q ^ 256 + (u + J + (h + B) * c + α * k)
    have pα : udn α := u2Q pg (uAiU (u2Q ph (u6g dB)) pb)
    have pβ : udn β := u2Q (u2Q pd (uAiU (u2Q ph (u6g dB)) pa)) (uAiU pα pj)
    have pP : udn P256 := u2Q (u2Q (uAiU pα ⟨q ^ 2, by ring⟩) (uAiU pβ ⟨q, rfl⟩))
      (u2Q (u2Q (u2Q pu (u6g dJ)) (uAiU (u2Q ph (u6g dB)) pc)) (uAiU pα pk))
    obtain ⟨Q, hQ⟩ := pP
    have du_deg : u.natDegree = 16384 := by
      rw [eu, natDegree_pow, udv η cou62 6 (by decide) (by decide +kernel)]; norm_num
    have dhB : (h + B).natDegree = 0 := Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
    have dα : α.natDegree = 0 := Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le (natDegree_mul_le.trans (by omega))))
    have dβ : β.natDegree = 0 := by
      have dj0 : j.natDegree = 0 := by rw [ej, natDegree_C]
      exact Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le
        ((natDegree_add_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
        (natDegree_mul_le.trans (by omega))))
    have dc_deg : c.natDegree = 8192 := by
      rw [ec, natDegree_pow, udv η coc62 5 (by decide) (by decide +kernel)]; norm_num
    have dk_deg : k.natDegree = 256 := by
      rw [ek, natDegree_pow, udv η cok62 0 (by decide) (by decide +kernel)]; norm_num
    have drest : (α * q ^ 512 + β * q ^ 256 + (J + (h + B) * c + α * k)).natDegree < 16384 := by
      refine (natDegree_add_le _ _).trans_lt (max_lt ((natDegree_add_le _ _).trans_lt (max_lt ?_ ?_))
        ((natDegree_add_le _ _).trans_lt (max_lt ((natDegree_add_le _ _).trans_lt (max_lt (by omega) ?_)) ?_)))
      · have h := natDegree_mul_le (p := α) (q := q ^ 512); rw [dα, natDegree_pow, dq] at h; omega
      · have h := natDegree_mul_le (p := β) (q := q ^ 256); rw [dβ, natDegree_pow, dq] at h; omega
      · have h := natDegree_mul_le (p := h + B) (q := c); rw [dhB, dc_deg] at h; omega
      · have h := natDegree_mul_le (p := α) (q := k); rw [dα, dk_deg] at h; omega
    have dP : P256.natDegree = 16384 := by
      have heq : P256 = u + (α * q ^ 512 + β * q ^ 256 + (J + (h + B) * c + α * k)) := by
        unfold P256; ring
      rw [heq, natDegree_add_eq_left_of_natDegree_lt (by rw [du_deg]; exact drest), du_deg]
    have qn : Q ≠ 0 := by intro z; rw [z, zero_pow (by decide)] at hQ; rw [hQ, natDegree_zero] at dP; omega
    have qd : Q.natDegree <= 64 := by rw [hQ, natDegree_pow] at dP; omega
    refine ⟨Q, qn, qd, fun x hRx hUx => ?_⟩
    have hLx : L.eval x = (q.eval x) ^ 256 := by
      have h1 : (e.eval x) ^ 256 * L.eval x + (p.eval x) ^ 256 = 0 := by
        simpa [L, eval_add, eval_mul, eval_pow] using hUx
      rw [he0, eval_C, hpe, eval_mul, eval_C, mul_pow] at h1
      exact mul_left_cancel₀ (pow_ne_zero 256 hc) (CharTwo.add_eq_zero.mp h1)
    have hkey : R ^ 2 + (h + B) * (R * e) = (α * L ^ 2 + β * L + (u + J + (h + B) * c + α * k)) * e ^ 2 := by
      have hV : V = R + (a * L + b * T + c) * e := by
        rw [rv, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      have hT : T = L ^ 2 + j * L + k := by
        change L ^ 2 = T + j * L + k at ll
        have h2 : (2 : F[X]) = 0 := CharTwo.two_eq_zero; linear_combination -ll - (j * L + k) * h2
      have h2 : (2 : F[X]) = 0 := CharTwo.two_eq_zero
      dsimp only [α, β]
      linear_combination rw0 + wn + (h + B) * e * hV + (g + (h + B) * b) * e ^ 2 * hT +
        (h + B) * (R * e) * h2
    have hev := congrArg (eval x) hkey
    have hRx' : R.eval x = 0 := hRx
    simp only [eval_add, eval_mul, eval_pow, hRx', zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, add_zero] at hev
    have hex : e.eval x ≠ 0 := by rw [he0, eval_C]; exact hc
    have h0 := (mul_eq_zero.mp hev.symm).resolve_right (pow_ne_zero 2 hex)
    have hQ0 : (Q.eval x) ^ 256 = 0 := by
      rw [<- eval_pow, <- hQ]
      simp only [P256, eval_add, eval_mul, eval_pow]
      rw [show (q.eval x) ^ 512 = ((q.eval x) ^ 256) ^ 2 by ring, <- hLx]
      exact h0
    exact eq_zero_of_pow_eq_zero hQ0
theorem uDih76_34_z0 {F : Type} [Field F] [CharP F 2] [IsAlgClosed F] (η : BF64 →+* F) {e p : F[X]} (en : e ≠ 0)
    (de : e.natDegree = 0) (gap : p.natDegree = 32) :
    uvA.Independent34 e (e * linear η high6 + p) (linear η low6) \/
      ∃ Q : F[X], Q ≠ 0 /\ Q.natDegree <= 64 /\
        ∀ x : F, (e * linear η high6 + p).eval x = 0 -> (e ^ 256 * linear η low6 + p ^ 256).eval x = 0 -> Q.eval x = 0 := by
  obtain ⟨T, V₀, W₀, N, a, b, j, k, m, n, c, d, g, h, u, t,
    dt, dv0, dw0, dn, an, bn, Dn, da, db, dd, dg, dh, pa, pb, pj, pk, pm, pn, pc, pd, pg, ph, pu, pt,
    ll, tt, rr, ss, eT, eV, eW, eN, ea, eb, ej, ek, em, en0, ec, ed, eg, eh, eu, et⟩ := uASq η
  let L := linear η low6; let R := e * linear η high6 + p
  have dl : L.natDegree = 128 := udv η low6 7 ujt.1 ujt.2
  set c0 : F := e.coeff 0
  have he0 : e = C c0 := eq_C_of_natDegree_eq_zero de
  have hc : c0 ≠ 0 := by intro z; apply en; rw [he0, z, map_zero]
  let q := C c0⁻¹ * p
  have dq : q.natDegree = 32 := by unfold q; rw [natDegree_C_mul (inv_ne_zero hc), gap]
  have hpe : p = C c0 * q := by
    unfold q; rw [<- mul_assoc, <- map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  let K := C ((e * V₀ + p).coeff 0 * c0⁻¹)
  have dK : K.natDegree = 0 := natDegree_C _
  let V := e * V₀ + p - K * e
  have hV0 : V.coeff 0 = 0 := by
    unfold V K; rw [coeff_sub, he0, coeff_C_mul, coeff_C_zero,
      mul_assoc, inv_mul_cancel₀ hc, mul_one, sub_self]
  have dv1 : V.natDegree <= 32 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le (natDegree_mul_le.trans (by omega)) gap.le)) (natDegree_mul_le.trans (by omega)))
  have rv : R = V + (a * L + b * T + (c + K)) * e := by unfold V L R; rw [rr]; ring
  by_cases vn : V = 0
  · right
    let P256 := b * q ^ 512 + (a + b * j) * q ^ 256 + (c + K + b * k)
    have pP : udn P256 := u2Q (u2Q (uAiU pb ⟨q ^ 2, by ring⟩) (uAiU (u2Q pa (uAiU pb pj)) ⟨q, rfl⟩))
      (u2Q (u2Q pc (u6g dK)) (uAiU pb pk))
    obtain ⟨Q, hQ⟩ := pP
    have dbq : (b * q ^ 512).natDegree = 16384 := by
      have qn0 : q ≠ 0 := by intro z; rw [z, natDegree_zero] at dq; omega
      rw [natDegree_mul bn (pow_ne_zero 512 qn0), db, natDegree_pow, dq]
    have drest : ((a + b * j) * q ^ 256 + (c + K + b * k)).natDegree < 16384 := by
      have dj0 : j.natDegree = 0 := by rw [ej, natDegree_C]
      have dc_deg : c.natDegree = 8192 := by rw [ec, natDegree_pow, udv η coc62 5 (by decide) (by decide +kernel)]; norm_num
      have dk_deg : k.natDegree = 256 := by rw [ek, natDegree_pow, udv η cok62 0 (by decide) (by decide +kernel)]; norm_num
      have dabj : (a + b * j).natDegree = 0 := Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le da.le (natDegree_mul_le.trans (by omega))))
      refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ((natDegree_add_le _ _).trans_lt (max_lt
        ((natDegree_add_le _ _).trans_lt (max_lt (by omega) (by omega))) ?_)))
      · have h := natDegree_mul_le (p := a + b * j) (q := q ^ 256); rw [dabj, natDegree_pow, dq] at h; omega
      · have h := natDegree_mul_le (p := b) (q := k); rw [db, dk_deg] at h; omega
    have dP : P256.natDegree = 16384 := by
      unfold P256; rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt (by rw [dbq]; exact drest), dbq]
    have qn : Q ≠ 0 := by intro z; rw [z, zero_pow (by decide)] at hQ; rw [hQ, natDegree_zero] at dP; omega
    have qd : Q.natDegree <= 64 := by rw [hQ, natDegree_pow] at dP; omega
    refine ⟨Q, qn, qd, fun x hRx hUx => ?_⟩
    have hLx : L.eval x = (q.eval x) ^ 256 := by
      have h1 : (e.eval x) ^ 256 * L.eval x + (p.eval x) ^ 256 = 0 := by
        simpa [L, eval_add, eval_mul, eval_pow] using hUx
      rw [he0, eval_C, hpe, eval_mul, eval_C, mul_pow] at h1
      exact mul_left_cancel₀ (pow_ne_zero 256 hc) (CharTwo.add_eq_zero.mp h1)
    have hkey : R = (b * L ^ 2 + (a + b * j) * L + (c + K + b * k)) * e := by
      have hT : T = L ^ 2 + j * L + k := by
        change L ^ 2 = T + j * L + k at ll
        have h2 : (2 : F[X]) = 0 := CharTwo.two_eq_zero; linear_combination -ll - (j * L + k) * h2
      rw [rv, vn, zero_add, hT]; ring
    have hev := congrArg (eval x) hkey
    have hRx' : R.eval x = 0 := hRx
    simp only [eval_add, eval_mul, eval_pow, hRx'] at hev
    have hex : e.eval x ≠ 0 := by rw [he0, eval_C]; exact hc
    have h0 := (mul_eq_zero.mp hev.symm).resolve_right hex
    have hQ0 : (Q.eval x) ^ 256 = 0 := by
      rw [<- eval_pow, <- hQ]
      simp only [P256, eval_add, eval_mul, eval_pow]
      rw [show (q.eval x) ^ 512 = ((q.eval x) ^ 256) ^ 2 by ring, <- hLx]
      exact h0
    exact eq_zero_of_pow_eq_zero hQ0
  · have hvp : 0 < V.natDegree := by
      by_contra h0; apply vn
      have hv0 : V.natDegree = 0 := by omega
      rw [eq_C_of_natDegree_eq_zero hv0, hV0, map_zero]
    have wt := pow_ne_zero 2 en
    have e2 := natDegree_pow e 2
    have t0 : T ≠ 0 := by intro z; rw [z, natDegree_zero] at dt; omega
    have td := natDegree_mul t0 wt
    let W₁ := e ^ 2 * W₀ + p ^ 2 - h * p * e + h * K * e ^ 2
    have ds : W₁.natDegree <= 64 := by
      unfold W₁; have := natDegree_pow p 2
      apply (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))))
      apply (natDegree_sub_le _ _).trans
      exact max_le ((natDegree_add_le _ _).trans (max_le
        (natDegree_mul_le.trans (by omega)) (by omega)))
        (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
    obtain ⟨A, dA, la, na, _⟩ := drop62 W₁ (T * e ^ 2) (by omega)
    have dw1 : (W₁ - A * (T * e ^ 2)).natDegree < 64 := by omega
    have dve := natDegree_mul vn en
    obtain ⟨B, dB, lw1, ne1, _⟩ := drop62 (W₁ - A * (T * e ^ 2)) (V * e) (by omega)
    let W2 := W₁ - A * (T * e ^ 2) - B * (V * e)
    let J : F[X] := C (W2.coeff 0 * (c0 ^ 2)⁻¹)
    have dJ : J.natDegree = 0 := natDegree_C _
    let W := W2 - J * e ^ 2
    have dJe2 : (J * e ^ 2).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
    have lw : W.natDegree <= (W₁ - A * (T * e ^ 2)).natDegree :=
      (natDegree_sub_le _ _).trans (max_le lw1 (by omega))
    have nw : W.natDegree < 64 := lw.trans_lt dw1
    have hW0 : W.coeff 0 = 0 := by
      unfold W J; rw [coeff_sub, he0, <- C_pow, coeff_C_mul, coeff_C_zero,
        mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hc), mul_one, sub_self]
    have ne : W.natDegree ≠ (V * e).natDegree := by
      change W2.natDegree ≠ (V * e).natDegree at ne1
      by_cases h20 : W2.natDegree = 0
      · have : W.natDegree <= 0 := (natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
        omega
      · have hlt : (J * e ^ 2).natDegree < W2.natDegree := by omega
        have hweq : W.natDegree = W2.natDegree := by
          unfold W; rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_neg]; exact hlt)]
        omega
    have rw0 : R ^ 2 = W + (h + B) * (V * e) + (d * L + (g + A) * T + (u + J)) * e ^ 2 := by
      unfold W W2 W₁ V L R; rw [add_pow_char _ _ 2, mul_pow, ss]; ring
    by_cases wn : W ≠ 0
    · left
      have ph' : udn (h + B) := u2Q ph (u6g dB)
      have pg' : udn (g + A) := u2Q pg (u6g dA)
      have pc' : udn (c + K) := u2Q pc (u6g dK)
      have pu' : udn (u + J) := u2Q pu (u6g dJ)
      have dh' : (h + B).natDegree = 0 := Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
      have dg' : (g + A).natDegree = 0 := Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))
      have hwp : 0 < W.natDegree := by
        by_contra h0; apply wn; have hv0 : W.natDegree = 0 := by omega
        rw [eq_C_of_natDegree_eq_zero hv0, hW0, map_zero]
      exact uBAw34 en dl dt (V := V) (W := W) rfl rfl dn vn wn (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        da db dd dg' dh' pa pb pj pk pm pn pc' pd pg' ph' pu' pt ll tt rv rw0
    · push Not at wn
      right
      let α := (g + A) + (h + B) * b
      let β := d + (h + B) * a + α * j
      let P256 := α * q ^ 512 + β * q ^ 256 + (u + J + (h + B) * (c + K) + α * k)
      have pα : udn α := u2Q (u2Q pg (u6g dA)) (uAiU (u2Q ph (u6g dB)) pb)
      have pβ : udn β := u2Q (u2Q pd (uAiU (u2Q ph (u6g dB)) pa)) (uAiU pα pj)
      have pP : udn P256 := u2Q (u2Q (uAiU pα ⟨q ^ 2, by ring⟩) (uAiU pβ ⟨q, rfl⟩))
        (u2Q (u2Q (u2Q pu (u6g dJ)) (uAiU (u2Q ph (u6g dB)) (u2Q pc (u6g dK)))) (uAiU pα pk))
      obtain ⟨Q, hQ⟩ := pP
      by_cases hPz : P256 = 0
      · exfalso
        have dA0 : A = C (A.coeff 0) := eq_C_of_natDegree_eq_zero dA
        have dB0 : B = C (B.coeff 0) := eq_C_of_natDegree_eq_zero dB
        have dJ0 : J = C (J.coeff 0) := eq_C_of_natDegree_eq_zero dJ
        have dK0 : K = C (K.coeff 0) := eq_C_of_natDegree_eq_zero dK
        let As := A.coeff 0
        let γ := η coh62 + B.coeff 0
        let αs := η cog62 + As + γ * η cob62
        let βs := η cod62 + γ * η coa62 + αs * η coj62
        obtain ⟨a_r, ha_r⟩ := IsAlgClosed.exists_pow_nat_eq αs (n := 256) (by decide)
        obtain ⟨g_r, hg_r⟩ := IsAlgClosed.exists_pow_nat_eq γ (n := 256) (by decide)
        obtain ⟨j_r, hj_r⟩ := IsAlgClosed.exists_pow_nat_eq (J.coeff 0 + γ * K.coeff 0) (n := 256) (by decide)
        have hQroot : (C a_r * q ^ 2 + C (η z0Dr + g_r * η z0Ar + a_r * η z0Jr) * q +
            linear η cou62 + C g_r * linear η coc62 + C a_r * linear η cok62 + C j_r) ^ 256 = P256 := by
          rw [show (256 : ℕ) = 2 ^ 8 by decide]
          simp only [add_pow_char_pow _ _ 2, mul_pow, <- C_pow]
          rw [show (2 ^ 8 : ℕ) = 256 by decide, <- map_pow, <- map_pow, <- map_pow,
            z0Dr_pow, z0Ar_pow, z0Jr_pow, ha_r, hg_r, hj_r, show (q ^ 2) ^ 256 = q ^ 512 by ring]
          dsimp only [P256, β, α]
          rw [ea, eb, ej, ek, ec, ed, eg, eh, eu, dA0, dB0, dJ0, dK0]
          simp only [αs, γ, As, map_add, map_mul, coeff_C_zero]
          ring
        have hQeq0 : C a_r * q ^ 2 + C (η z0Dr + g_r * η z0Ar + a_r * η z0Jr) * q +
            linear η cou62 + C g_r * linear η coc62 + C a_r * linear η cok62 + C j_r = 0 :=
          eq_zero_of_pow_eq_zero (hQroot.trans hPz)
        have hw_id : e ^ 2 * (q ^ 2 + C γ * q + linear η coW62 + C (γ + η coh62) * linear η coV62 +
            C As * linear η coT62 + C (γ * K.coeff 0 + J.coeff 0)) = 0 := by
          have heq : W = e ^ 2 * (q ^ 2 + C γ * q + linear η coW62 + C (γ + η coh62) * linear η coV62 +
              C As * linear η coT62 + C (γ * K.coeff 0 + J.coeff 0)) := by
            have h2 : (2 : F[X]) = 0 := CharTwo.two_eq_zero
            unfold W W2 W₁ V
            rw [eW, eV, eT, eh, dA0, dB0, dJ0, dK0, hpe, he0]
            simp only [γ, As, map_add, map_mul, CharTwo.sub_eq_add, coeff_C_zero]
            linear_combination -(C c0 ^ 2 * C (η coh62) * linear η coV62) * h2
          rw [<- heq, wn]
        have hw_poly := (mul_eq_zero.mp hw_id).resolve_left (pow_ne_zero 2 en)
        refine z0_no_WQ η As γ a_r g_r q dq ha_r hg_r ?_ ?_
        · intro k hk
          have h1 := congrArg (fun f : F[X] => f.coeff (2 ^ k)) hw_poly
          rw [coeff_add, coeff_C, if_neg (by positivity), add_zero, coeff_zero] at h1
          exact h1
        · intro k hk
          have h1 := congrArg (fun f : F[X] => f.coeff (2 ^ k)) hQeq0
          rw [coeff_add, coeff_C, if_neg (by positivity), add_zero, coeff_zero] at h1
          exact h1
      · have dhB : (h + B).natDegree = 0 := Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
        have dgA : (g + A).natDegree = 0 := Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))
        have dα : α.natDegree = 0 := Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dgA.le (natDegree_mul_le.trans (by omega))))
        have dβ : β.natDegree = 0 := by
          have dj0 : j.natDegree = 0 := by rw [ej, natDegree_C]
          exact Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le
            ((natDegree_add_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
            (natDegree_mul_le.trans (by omega))))
        have du_deg : u.natDegree = 16384 := by rw [eu, natDegree_pow, udv η cou62 6 (by decide) (by decide +kernel)]; norm_num
        have dc_deg : c.natDegree = 8192 := by rw [ec, natDegree_pow, udv η coc62 5 (by decide) (by decide +kernel)]; norm_num
        have dk_deg : k.natDegree = 256 := by rw [ek, natDegree_pow, udv η cok62 0 (by decide) (by decide +kernel)]; norm_num
        have dcK : (c + K).natDegree <= 8192 := (natDegree_add_le _ _).trans (max_le (by omega) (by omega))
        have dhK : (h * K).natDegree = 0 := Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
        have dP : P256.natDegree <= 16384 := by
          unfold P256
          refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
            (by have h := natDegree_mul_le (p := α) (q := q ^ 512); rw [dα, natDegree_pow, dq] at h; omega)
            (by have h := natDegree_mul_le (p := β) (q := q ^ 256); rw [dβ, natDegree_pow, dq] at h; omega)))
            ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
              ((natDegree_add_le _ _).trans (max_le (by omega) (by omega)))
              (natDegree_mul_le.trans (by rw [dhB]; omega))))
              (by have h := natDegree_mul_le (p := α) (q := k); rw [dα, dk_deg] at h; omega))))
        have qn : Q ≠ 0 := by intro z; apply hPz; rw [hQ, z, zero_pow (by decide)]
        have qd : Q.natDegree <= 64 := by rw [hQ, natDegree_pow] at dP; omega
        refine ⟨Q, qn, qd, fun x hRx hUx => ?_⟩
        have hLx : L.eval x = (q.eval x) ^ 256 := by
          have h1 : (e.eval x) ^ 256 * L.eval x + (p.eval x) ^ 256 = 0 := by
            simpa [L, eval_add, eval_mul, eval_pow] using hUx
          rw [he0, eval_C, hpe, eval_mul, eval_C, mul_pow] at h1
          exact mul_left_cancel₀ (pow_ne_zero 256 hc) (CharTwo.add_eq_zero.mp h1)
        have hkey : R ^ 2 + (h + B) * (R * e) =
            (α * L ^ 2 + β * L + (u + J + (h + B) * (c + K) + α * k)) * e ^ 2 := by
          have hV : V = R + (a * L + b * T + (c + K)) * e := by
            rw [rv, add_assoc, CharTwo.add_self_eq_zero, add_zero]
          have hT : T = L ^ 2 + j * L + k := by
            change L ^ 2 = T + j * L + k at ll
            have h2 : (2 : F[X]) = 0 := CharTwo.two_eq_zero; linear_combination -ll - (j * L + k) * h2
          have h2 : (2 : F[X]) = 0 := CharTwo.two_eq_zero
          dsimp only [α, β]
          linear_combination rw0 + wn + (h + B) * e * hV + ((g + A) + (h + B) * b) * e ^ 2 * hT +
            (h + B) * (R * e) * h2
        have hev := congrArg (eval x) hkey
        have hRx' : R.eval x = 0 := hRx
        simp only [eval_add, eval_mul, eval_pow, hRx', zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, add_zero] at hev
        have hex : e.eval x ≠ 0 := by rw [he0, eval_C]; exact hc
        have h0 := (mul_eq_zero.mp hev.symm).resolve_right (pow_ne_zero 2 hex)
        have hQ0 : (Q.eval x) ^ 256 = 0 := by
          rw [<- eval_pow, <- hQ]
          simp only [P256, eval_add, eval_mul, eval_pow]
          rw [show (q.eval x) ^ 512 = ((q.eval x) ^ 256) ^ 2 by ring, <- hLx]
          exact h0
        exact eq_zero_of_pow_eq_zero hQ0
end
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end UnitNarrow62Zero
section UnitNarrow62
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ucw uoI
open scoped BigOperators Classical
noncomputable section
namespace umz
variable {F : Type} [Field F]
section StratumAndPrice62
variable [CharP F 2]
variable {S : Source F} {p : F[X]} (η : BF64 →+* F)
local notation "Hi" => linear η high6
local notation "Lo" => linear η low6
attribute [local irreducible] linear
theorem uAds (f : Frame S 256 8192 Hi Lo p)
    (k c n r M : ℕ)
    (cc : max S.e.natDegree p.natDegree <= c)
    (pos : 0 < r) (low : r <= 256)
    (high : k + 8192 + n * S.U.natDegree < (M + 1) * r)
    (count : (c + k + 1) * r < (n + 1) * (2 * (k + 1)))
    (pass : ∀ A1 A0 : F[X], A1.natDegree <= k -> A0.natDegree <= k ->
      S.U ∣ A1 * Hi + A0 -> A1 = 0 /\ A0 = 0) : Cut S M := by
  have dh : (Hi).natDegree = 8192 := udv η high6 13 unA.1 unA.2
  obtain ⟨e0,e1⟩:=f.u4e dh (by decide) c cc
  obtain ⟨_, _, pu, pv⟩ := f.pack (le_refl _)
  have dv : (S.e ^ S.ℓ).natDegree <= S.U.natDegree := by rw [natDegree_pow, f.len, f.top]; omega
  let u := S.e ^ S.ℓ
  let B (z : Fin (n + 1) × Fin 2 × Fin (k + 1)) : F[X] :=
    Hi ^ z.2.1.val * Polynomial.X ^ z.2.2.val * u ^ z.1.val * S.U ^ (n - z.1.val)
  have pk (z : Fin (n + 1) × Fin 2 × Fin (k + 1)) : Packed S 1 (n * S.ℓ) (c + k) (B z) := by
    have p1 : Packed S 1 0 c (Hi ^ z.2.1.val) := by
      have hz : z.2.1.val = 0 \/ z.2.1.val = 1 := by omega
      rcases hz with h0 | h1
      · rw [h0, pow_zero]; exact e0
      · rw [h1, pow_one]; exact e1
    have p2 : Packed S 1 0 (c + k) (Hi ^ z.2.1.val * Polynomial.X ^ z.2.2.val) :=
      (p1.shift z.2.2.val).raise (by have := z.2.2.isLt; omega)
    have q := (p2.mul (pv.pow z.1.val)).mul (pu.pow (n - z.1.val))
    simp only [mul_zero, add_zero, zero_add] at q
    rw [<- add_mul, Nat.add_sub_of_le (show z.1.val <= n by omega)] at q
    exact q
  have top (z : Fin (n + 1) × Fin 2 × Fin (k + 1)) : (B z).natDegree <= k + 8192 + n * S.U.natDegree := by
    have d1 : z.2.1.val <= 1 := by omega
    have d2 : z.2.2.val <= k := by have := z.2.2.isLt; omega
    apply natDegree_mul_le.trans
    apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
    rw [add_assoc]
    refine Nat.add_le_add ?_ ?_
    · apply natDegree_mul_le.trans
      rw [natDegree_pow, dh, natDegree_X_pow]
      omega
    · have h1 : (u ^ z.1.val).natDegree <= z.1.val * S.U.natDegree := by
        rw [natDegree_pow]; exact Nat.mul_le_mul_left _ dv
      have h2 : (S.U ^ (n - z.1.val)).natDegree <= (n - z.1.val) * S.U.natDegree := by
        rw [natDegree_pow]
      apply le_trans (Nat.add_le_add h1 h2)
      rw [<- add_mul, Nat.add_sub_of_le (show z.1.val <= n by omega)]
  have inj (w : Fin (n + 1) × Fin 2 × Fin (k + 1) -> F) (ne : w ≠ 0) : (∑ z, C (w z) * B z) ≠ 0 := by
    let rA (j : Fin (n + 1)) (b : Fin 2) : F[X] := row (fun t => w (j, b, t))
    let W (j : Fin (n + 1)) : F[X] := rA j 1 * Hi + rA j 0
    have hW (j : Fin (n + 1)) (hd : S.U ∣ W j) : rA j 1 = 0 /\ rA j 0 = 0 :=
      pass (rA j 1) (rA j 0) (row_deg _) (row_deg _) hd
    have hpass (j : Fin (n + 1)) (hd : S.U ∣ W j) : W j = 0 := by
      obtain ⟨h1, h0⟩ := hW j hd
      simp [W, h1, h0]
    intro zero
    have hsum : (∑ j : Fin (n + 1), W j * u ^ j.val * S.U ^ (n - j.val)) = 0 := by
      rw [<- zero, Fintype.sum_prod_type]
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
    have z := uk4.layers f.un f.redU n W hpass hsum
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
private theorem uDKt (y : ℕ) (lo : 2151 <= y) (dy : 256 ∣ y) (a : y ≠ 4096) (b : y ≠ 8192) :
    Function.Injective (fun z : Fin (1 + 1) × Fin (16 + 1) × Fin (0 + 1) × Fin (255 + 1) =>
      z.1.val * 8192 + z.2.1.val * y + z.2.2.1.val * 0 + z.2.2.2.val) := by
  have aux (i j i' j' x x' : ℕ) (li : i <= 1) (lxx : x <= 255) (lx : x' <= 255)
      (h : i * 8192 + j * y + x = i' * 8192 + j' * y + x') (li' : i' <= 1) : j <= j' := by
    by_contra! ne
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le ne.le
    rw [hv, add_mul] at h
    have sm : v <= 3 := by
      by_contra! bad
      have bound : 4 * 2151 <= v * y := Nat.mul_le_mul bad lo
      omega
    have big : 1 <= v := by omega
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
  have hl : (Lo).derivative=C (η (elt 0xd1a5130963a5418d)) := by
    simp only [linear,low6,ucw.leval,RingHom.comp_apply,derivative_add,derivative_mul,
      derivative_C,derivative_X,sq,mul_zero,mul_one,zero_mul,zero_add,add_zero,map_zero]
  have hu : S.U.derivative=C (η (elt 0xd1a5130963a5418d))*S.e^S.ℓ := by
    rw [f.eu,f.len,derivative_add,derivative_mul,hd,hd,hl,mul_zero,add_zero,add_zero]
  have zn : (elt 0xd1a5130963a5418d) ≠ 0 := by decide +kernel
  have nn : η (elt 0xd1a5130963a5418d) ≠ 0 := fun h=>zn (η.injective (h.trans (map_zero η).symm))
  change IsCoprime S.U S.U.derivative
  rw [hu]
  have u : IsUnit (C (η (elt 0xd1a5130963a5418d)) : F[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr nn)
  obtain ⟨Q,hQ⟩ := (u.dvd : (C (η (elt 0xd1a5130963a5418d)) : F[X]) ∣ 1)
  obtain ⟨a,b,e⟩ := f.redU
  refine ⟨a,b*Q,?_⟩
  linear_combination e-(b*S.e^S.ℓ)*hQ
theorem pass62 [IsAlgClosed F] (f : Frame S 256 8192 Hi Lo p)
    {R : Finset F} (rt : ujy.Joint S R)
    (lo : 3200 <= S.U.natDegree) (hi : S.U.natDegree <= 9344)
    (k : ℕ) (kr : k + max S.e.natDegree p.natDegree < R.card)
    (ku : k + (8319 + 164*S.U.natDegree)/256 < S.U.natDegree)
    (A B : F[X]) (da : A.natDegree <= k) (db : B.natDegree <= k)
    (dvd : S.U ∣ A * Hi + B) : A = 0 /\ B = 0 := by
  have u : ∀ x:F, S.U.eval x = 0 -> (A * Hi + B).eval x = 0 := by
    obtain ⟨Q,eq⟩ := dvd
    intro x hx
    rw [eq,eval_mul,hx,zero_mul]
  have z : A * p + B * S.e = 0 := by
    apply ujy.vanish_on _ R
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
    have good : ujy.Joint S (T \ A.roots.toFinset) := by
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
    have c:=ujy.cut_card (unL.uAHQ η f lo hi) good
    have b:T.card <= (T \ A.roots.toFinset).card + A.roots.toFinset.card := Finset.card_le_card_sdiff_add_card
    have d:=A.roots.toFinset_card_le.trans (card_roots' A)
    omega
  rw [zero,zero_mul,zero_add] at z
  exact ⟨zero,(mul_eq_zero.mp z).resolve_right f.en⟩
theorem uC81 [IsAlgClosed F] (f : Frame S 256 8192 Hi Lo p)
    {R : Finset F} (rt : ujy.Joint S R) (hi : S.U.natDegree <= 8192) :
    3 * R.card <= 4300 + S.U.natDegree := by
  have d:=f.top
  by_cases small : S.U.natDegree < 3200
  · have low : R.card <= S.U.natDegree := by
      by_contra! h
      exact f.un (ujy.vanish_on S.U R h (fun x hx => (rt _ hx).2.1))
    by_cases epos:0<S.e.natDegree
    · have c := ujy.cut_card (uk4.uAZf η f epos (by omega)) rt
      omega
    by_cases tiny : S.U.natDegree <= 2150
    · omega
    have e0:S.e.natDegree=0:=by omega
    have cc:0+max 0 p.natDegree<=32:=by omega
    obtain ⟨u,v⟩:=f.axes e0 (T:=S.U.natDegree) (by omega) cc
    have cut : Cut S ((8447 + 16 * S.U.natDegree) / 29) := by
      apply grid u v (flat S) 1 16 0 255 29 _ (by decide) (by rw [f.len]; decide)
      · exact uDKt _ (by omega) (by omega) (by omega) (by omega)
      · omega
      · decide
    have c:=ujy.cut_card cut rt
    omega
  by_contra! h
  by_cases sm : S.U.natDegree <= 4480
  · have c:=ujy.cut_card (unL.uAHQ η f (by omega) (by omega)) rt
    omega
  by_cases med : S.U.natDegree <= 7808
  · have cut := uAds η f 1500 31 130 255 ((9692+130*S.U.natDegree)/255)
      (by omega) (by decide) (by decide) (by omega) (by decide)
      (pass62 η f rt (by omega) (by omega) 1500 (by omega) (by omega))
    have c := ujy.cut_card cut rt
    omega
  have cut := uAds η f 2720 32 128 255 ((10912+128*S.U.natDegree)/255)
      (by omega) (by decide) (by decide) (by omega) (by decide)
      (pass62 η f rt (by omega) (by omega) 2720 (by omega) (by omega))
  have c := ujy.cut_card cut rt
  omega
theorem high62 [PerfectRing F 2] (f : Frame S 256 8192 Hi Lo p)
    {R : Finset F} (rt : ujy.Joint S R) (lo : 14208 <= S.U.natDegree) :
    3 * R.card <= 4550 + S.U.natDegree := by
  have d:=f.top
  by_cases hi:S.U.natDegree <= 17152
  · have c:=ujy.cut_card (uADQ.uBCB η f (by omega) hi) rt
    omega
  by_cases med:S.U.natDegree <= 20352
  · have hd:(Hi).natDegree=8192:=udv η high6 13 unA.1 unA.2
    have cut:=f.uDGl hd 2 1 800 80 5 ((17184+S.U.natDegree)/5)
      (by omega) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
    have c:=ujy.cut_card cut rt
    omega
  have j:=f.jd
  have b:R.card <= S.J.natDegree:=by
    by_contra! h
    exact f.jn (ujy.vanish_on S.J R h (fun x hx=>(rt x hx).1))
  omega
theorem uAeU [IsAlgClosed F] {R : Finset F}
    (f : Frame S 256 8192 Hi Lo p) (rt : ujy.Joint S R) :
    3 * R.card <= 4550 + S.U.natDegree := by
  by_cases h:S.U.natDegree<=8192
  · have := uC81 η f rt h
    omega
  by_cases l:14208<=S.U.natDegree
  · exact high62 η f rt l
  have t:=f.top
  have lo:8192<S.U.natDegree:=by omega
  have hi:S.U.natDegree<=14080:=by omega
  have lo':8192 < max (256 * S.e.natDegree + 128) (256 * p.natDegree):=by omega
  have hi':max S.e.natDegree p.natDegree <= 55:=by omega
  have hd:(Hi).natDegree=8192:=udv η high6 13 unA.1 unA.2
  have cop:IsCoprime p S.e:=by
    obtain ⟨u,v,eq⟩:=f.red
    rw[f.ej] at eq
    refine ⟨u,u*Hi+v,?_⟩
    linear_combination eq
  by_cases d16:p.natDegree=S.e.natDegree+16
  · rcases uDPm η f.en cop lo' hi' d16 with a|⟨s,a⟩
    · exact uvA.price f rt hd lo.le hi a
    exact uvA.uBCA f rt hd (by omega) hi a
  by_cases d32:p.natDegree=S.e.natDegree+32
  · rcases uDih η f.en cop lo' hi' d32 with a|⟨s,a⟩
    · exact uvA.price f rt hd lo.le hi a
    exact uvA.uBCA f rt hd (by omega) hi a
  apply uvA.price f rt hd lo.le hi
  by_cases d8:p.natDegree=S.e.natDegree+8
  · exact uAuI η f.en cop lo' hi' d8
  exact uAz7 η f.en cop lo' (by omega) d8 d16 d32
theorem uAib [IsAlgClosed F] {R:Finset F} (f:Frame S 256 8192 Hi Lo p)
 (rt:ujy.Joint S R) (lo:12416<S.U.natDegree) (hi:S.U.natDegree<14976):
 8*R.card<=17312+2*S.U.natDegree \/
 ((S.U.natDegree=256*S.e.natDegree+2048 \/ S.U.natDegree=256*S.e.natDegree+4096) /\
  7*R.card<=25794+S.U.natDegree) \/ S.U.natDegree=256*S.e.natDegree+8192:=by
 have t:=f.top
 have hd:(Hi).natDegree=8192:=udv η high6 13 unA.1 unA.2
 by_cases eq:p.natDegree=S.e.natDegree+32
 ·right;right;omega
 by_cases gap:p.natDegree=S.e.natDegree+8 \/ p.natDegree=S.e.natDegree+16
 ·have sep:S.U.natDegree=256*S.e.natDegree+2048 \/ S.U.natDegree=256*S.e.natDegree+4096:=by omega
  have cut:=f.uCHt hd 3 58 1218 7 ((25794+S.U.natDegree)/7)
    (by omega) le_rfl sep (by decide) (by decide) (by omega) (by decide)
  have :=ujy.cut_card cut rt
  exact .inr (.inl ⟨sep,by omega⟩)
 left
 have cop:IsCoprime p S.e:=by
  obtain ⟨a,b,ab⟩:=f.red
  rw[f.ej] at ab
  refine ⟨a,a*Hi+b,?_⟩
  linear_combination ab
 apply uvA.uBCD f rt hd (by omega) (by omega)
 exact uAz7 η f.en cop (by omega) (by omega) (by omega) (by omega) eq
end StratumAndPrice62
end umz
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
end UnitNarrow62
section UnitZSimple60
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ujy
open Polynomial ucw ucG ufC
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
section
theorem u6n (p:F[X]) (x:F) (hp':p.derivative≠0):
  p.rootMultiplicity x-1<=p.derivative.rootMultiplicity x:=by
 set k:=p.rootMultiplicity x with hk
 by_cases h0:k=0
 ·omega
 ·have hdvd:(Polynomial.X-Polynomial.C x)^k∣p:=hk ▸ pow_rootMultiplicity_dvd p x
  rcases hdvd with ⟨q,hq⟩
  have hpow:(Polynomial.X-Polynomial.C x)^k=(Polynomial.X-Polynomial.C x)^(k-1)*(Polynomial.X-Polynomial.C x):=by
   conv_lhs=> rw[<- Nat.sub_add_cancel (Nat.pos_of_ne_zero h0),pow_succ]
  have hderiv:(Polynomial.X-Polynomial.C x)^(k-1)∣p.derivative:=by
   rw[hq,derivative_mul,derivative_pow]
   refine dvd_add ?_ ?_
   ·refine ⟨C (k:F)*(Polynomial.X-Polynomial.C x).derivative*q, ?_⟩
    ring
   ·rw[hpow]
    exact ⟨(Polynomial.X-Polynomial.C x)*q.derivative,by ring⟩
  exact (Polynomial.le_rootMultiplicity_iff hp').mpr hderiv
theorem uAP5 (P:F[X]):P.derivative.derivative=0:=by
 have hddP:P.derivative.derivative=0:=by
  ext n
  rw[Polynomial.coeff_derivative,Polynomial.coeff_derivative,Polynomial.coeff_zero]
  have hmul:((n:F)+1)*((n:F)+1+1)=0:=by
   have h2F:(2:F)=0:=CharTwo.two_eq_zero
   by_cases hev:n % 2=0
   ·have:((n+2:ℕ):F)=0:=by
     have hdiv:n+2=2*((n+2)/2):=by omega
     calc
      ((n+2:ℕ):F)=((2*((n+2)/2):ℕ):F):=congrArg Nat.cast hdiv
      _=(2:F)*(((n+2)/2:ℕ):F):=by push_cast;rfl
      _=0:=by rw[h2F,zero_mul]
    have hrew:(n:F)+1+1=((n+2:ℕ):F):=by push_cast;ring
    rw[hrew,this,mul_zero]
   ·have:((n+1:ℕ):F)=0:=by
     have hdiv:n+1=2*((n+1)/2):=by omega
     calc
      ((n+1:ℕ):F)=((2*((n+1)/2):ℕ):F):=congrArg Nat.cast hdiv
      _=(2:F)*(((n+1)/2:ℕ):F):=by push_cast;rfl
      _=0:=by rw[h2F,zero_mul]
    have hrew:(n:F)+1=((n+1:ℕ):F):=by push_cast;ring
    rw[hrew,this,zero_mul]
  calc
   P.coeff (n+1+1)*(((n+1:ℕ):F)+1)*((n:F)+1)
    = P.coeff (n+1+1)*(((n:F)+1)*((n:F)+1+1)):=by push_cast;ring
   _=0:=by rw[hmul,mul_zero]
 exact hddP
end
section
theorem uAcz (p:F[X]) (x:F) (pn:p≠0)
  (odd:p.rootMultiplicity x%2=1):
  p.derivative≠0/\p.derivative.rootMultiplicity x+1=p.rootMultiplicity x:=by
 let m:=p.rootMultiplicity x
 let ell:=Polynomial.X-C x
 obtain ⟨g,e,gd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn x
 have gn:g.eval x≠0:=fun z=> gd (dvd_iff_isRoot.mpr z)
 have mc:(m:F)≠0:=by
  intro zero
  have d:=(CharP.cast_eq_zero_iff F 2 m).mp zero
  have t:=Nat.mod_eq_zero_of_dvd d
  change m%2=1 at odd
  omega
 have mp:m-1+1=m:=by change m%2=1 at odd;omega
 let H:=C (m:F)*g+ell*g.derivative
 have Hx:H.eval x≠0:=by
  simpa [H,ell,eval_add,eval_mul] using (mul_ne_zero mc gn)
 have Hn:H≠0:=fun z=> Hx (by simp[z])
 have h:p.derivative=ell^(m-1)*H:=by
  rw[e,derivative_mul,derivative_X_sub_C_pow]
  change C (m:F)*ell^(m-1)*g+ell^m*g.derivative=_
  conv_lhs=> arg 2;arg 1;rw[<-mp,pow_succ]
  unfold H
  ring
 have en:p.derivative≠0:=by
  rw[h]
  exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn
 refine ⟨en,?_⟩
 rw[h,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn),
  rootMultiplicity_eq_zero Hx]
 change ((Polynomial.X-C x)^(m-1)).rootMultiplicity x+0+1=m
 rw[rootMultiplicity_X_sub_C_pow,add_zero,mp]
abbrev uARU (S:Source F) (η:BF64 →+* F) (p:F[X]):=
 Frame S 256 8192 (linear η high6) (linear η low6) p
theorem uA8i (η:BF64 →+* F) (u v M:F[X])
  (un:u≠0) (vn:v≠0) (red:IsCoprime u v)
  (sm:u.natDegree=v.natDegree+8192)
  (eq:M=linear η low6+(linear η high6)^(2^8)):
  ∃ (S:Source F) (p:F[X]),uARU S η p/\S.J=u/\S.e=v /\
   S.U=M*v^(2^8)+u^(2^8):=by
 let Lp:=linear η low6
 let Hp:=linear η high6
 let p:=u+Hp*v
 let U:=M*v^(2^8)+u^(2^8)
 let S:Source F:=⟨v,u,U,2^8⟩
 have ej:u=Hp*v+p:=by
  unfold p
  linear_combination -(Hp*v)*CharTwo.two_eq_zero (R:=F[X])
 have eu:U=Lp*v^(2^8)+p^(2^8):=by
  unfold U p
  rw[eq,add_pow_char_pow _ _ 2,mul_pow]
  unfold Lp Hp
  ring
 have dt:Lp.natDegree=128:=udv η low6 7 (by decide) (by decide +kernel)
 have ln:Lp≠0:=by intro n;rw[n,natDegree_zero] at dt;omega
 have top:U.natDegree=max (256*v.natDegree+128) (256*p.natDegree):=by
  have d1:(Lp*v^(2^8)).natDegree=256*v.natDegree+128:=by
   rw[natDegree_mul ln (pow_ne_zero _ vn),dt,natDegree_pow,add_comm]
   rfl
  have d2:(p^(2^8)).natDegree=256*p.natDegree:=natDegree_pow _ _
  rw[eu]
  rcases lt_or_gt_of_ne (show (Lp*v^(2^8)).natDegree≠(p^(2^8)).natDegree by omega) with lt|gt
  ·rw[natDegree_add_eq_right_of_natDegree_lt lt,d2,max_eq_right (by omega)]
  ·rw[natDegree_add_eq_left_of_natDegree_lt gt,d1,max_eq_left (by omega)]
 have nz:U≠0:=by intro n;rw[n,natDegree_zero] at top;omega
 have cop:IsCoprime U (v^(2^8)):=by
  have r:IsCoprime (u^(2^8)) (v^(2^8)):=red.pow
  obtain ⟨a,b,t⟩:=r
  refine ⟨a,b-a*M,?_⟩
  unfold U
  linear_combination t
 exact ⟨S,p,⟨rfl,⟨8,rfl⟩,un,vn,nz,red,cop,add_linear _ _,add_linear _ _,ej,eu,sm,top⟩,
  rfl,rfl,rfl⟩
theorem uCWd [IsAlgClosed F] (η:BF64 →+* F) (M B J D:F[X]) (μ:F)
  (eq:M=linear η low6+(linear η high6)^(2^8))
  (deg:M.natDegree=2097152) (dn:D≠0) (jn:J≠0)
  (mn:M≠0) (nn:μ≠0)
  (small:B.natDegree<=424000)
  (id:J=M*D+C μ*B) (zero: ∀ i,i<8->hasseD (2^i) J D=0):
  ∃ (S:Source F) (p g:F[X]),uARU S η p/\g≠0 /\
   J=g*S.J^(2^8)/\D=g*S.e^(2^8)/\S.U.natDegree+g.natDegree=B.natDegree:=by
 obtain ⟨g,u,v,gn,un,vn,cop,hj,hd⟩:=pair_frob J D jn dn 8 zero
 have lo:(C μ*B).natDegree<(M*D).natDegree:=by
  rw[natDegree_C_mul nn,natDegree_mul mn dn,deg];omega
 have sz:u.natDegree=v.natDegree+8192:=by
  have deg':J.natDegree=(M*D).natDegree:=by
   rw[id,natDegree_add_eq_left_of_natDegree_lt lo]
  rw[natDegree_mul mn dn,hj,hd,natDegree_mul gn (pow_ne_zero _ un),
   natDegree_mul gn (pow_ne_zero _ vn),natDegree_pow,natDegree_pow,deg] at deg'
  norm_num at deg'
  omega
 obtain ⟨S,p,f,us,vs,hu⟩:=uA8i η u v M un vn cop sz eq
 have src:S.U*g=C μ*B:=by
  rw[hu]
  rw[hj,hd] at id
  linear_combination id+M*(g*v^(2^8))*CharTwo.two_eq_zero (R:=F[X])
 have degs:=congrArg natDegree src
 rw[natDegree_mul f.un gn,natDegree_C_mul nn] at degs
 exact ⟨S,p,g,f,gn,by rw[us,hj],by rw[vs,hd],degs⟩
def uAQv (L:Type) [Field L] [CharP L 2] : Prop :=
 ∀ {S:Source L} {η:BF64 →+* L} {p:L[X]} (f:uARU S η p) {R:Finset L},
   Joint S R -> 8192<S.U.natDegree -> 3*R.card<=4550+S.U.natDegree
theorem uCRU (L:Type) [Field L] [CharP L 2] [IsAlgClosed L] : uAQv L := by
 intro S η p f R rt _
 exact umz.uAeU η f rt
end
end
end ProximityPrize.SubmissionBinaryLower.ujy
end
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.ujy
open umy ufC uqc
open Polynomial ucw ucG
open ubQ (uj9 ujo)
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
section
theorem both60 (x:F) (J D:F[X]) (k:ℕ) (hn:hasseD k J D≠0):
  J.rootMultiplicity x+D.rootMultiplicity x<=(hasseD k J D).rootMultiplicity x+k:=by
 apply Nat.sub_le_iff_le_add.mp
 apply (le_rootMultiplicity_iff hn).mpr
 have loss (P:F[X]):(X-C x)^(P.rootMultiplicity x-k)∣hasseDeriv k P:=by
  obtain ⟨U,h⟩:=pow_rootMultiplicity_dvd P x
  have t:=u0x x U (P.rootMultiplicity x) k
  rwa [<-h] at t
 apply dvd_add
 ·have h:=mul_dvd_mul (pow_rootMultiplicity_dvd D x) (loss J)
  rw[<-pow_add] at h
  exact (pow_dvd_pow _ (by omega)).trans h
 ·have h:=mul_dvd_mul (pow_rootMultiplicity_dvd J x) (loss D)
  rw[<-pow_add] at h
  exact (pow_dvd_pow _ (by omega)).trans h
private theorem uCc7 {F:Type*} [Field F] [CharP F 2] {J D:F[X]} {x:F}
  (jn:J≠0) (dn:D≠0) (four:4∣J.rootMultiplicity x) (hz:hasseD 2 J D=0)
  (two:D.rootMultiplicity x=2):False:=by
 obtain ⟨U,hU⟩:=pow_rootMultiplicity_dvd J x
 have hu:U.eval x≠0:=by
  intro h
  apply (rootMultiplicity_le_iff jn x _).mp le_rfl
  rw[pow_succ]
  obtain ⟨v,hv⟩:=dvd_iff_isRoot.mpr (show IsRoot U x from h)
  exact ⟨v,hU.trans (by rw[hv,mul_assoc])⟩
 obtain ⟨d,hd⟩:=four
 let A:=(Polynomial.X-C x)^d
 have eq:J=A^(2^2)*U:=by
  unfold A
  rw[<-pow_mul,show d*2^2=J.rootMultiplicity x by omega]
  exact hU
 have an:A^(2^2)≠0:=by intro n;rw[eq,n,zero_mul] at jn;contradiction
 unfold hasseD at hz
 rw[eq,u2a _ _ 2 2 (by decide),ite_eq_right (by decide:(2:ℕ)≠2^2),add_zero,
  mul_left_comm D,mul_assoc (A^_),<-mul_add] at hz
 have z:hasseD 2 D U=0:=by
  unfold hasseD
  have e:=(mul_eq_zero.mp hz).resolve_left an
  linear_combination e
 have div:4∣D.rootMultiplicity x:=u7w x D U dn hu 1 (by omega) z
 omega
private theorem uDz8 (P:F[X]) (x:F) (pn:P≠0) (zero:P.rootMultiplicity x=0):P.eval x≠0:=
 fun t=>Nat.ne_of_gt ((rootMultiplicity_pos pn).mpr t) zero
end
end ProximityPrize.SubmissionBinaryLower.ujy
end
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ujy
open ubQ (uj9 ujo)
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
theorem uAXB (a c M W d v:F[X]) (μ:F) (mn:μ≠0) (wn:W≠0)
  (dn:d≠0) (grad:(a*c).derivative=W)
  (normal:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4)):
  ∃ U:F[X],M.derivative=C μ/\C μ*U^4=a^2*(C μ*(a*c)+W*M):=by
 have wd:W.derivative=0:=by rw[<-grad];exact uAP5 _
 have de:=congrArg derivative normal
 simp only[derivative_mul,derivative_C,derivative_add,uAD3,ur4,
  zero_mul,mul_zero,zero_add,add_zero,wd,grad] at de
 have md:M.derivative=C μ:=by
  apply mul_left_cancel₀ (mul_ne_zero wn (pow_ne_zero 4 dn))
  linear_combination -de
 have un:C μ*C (μ⁻¹)=(1:F[X]):=by rw[<-map_mul,mul_inv_cancel₀ mn,map_one]
 have eq:C μ*(a*v)^4=d^4*(a^2*(C μ*(a*c)+W*M)):=by
  linear_combination -(a^2)*normal- (a^2*W*M*d^4)*CharTwo.two_eq_zero (R:=F[X])
 have dv:d∣a*v:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp
  refine ⟨C (μ⁻¹)*(a^2*(C μ*(a*c)+W*M)),?_⟩
  linear_combination C (μ⁻¹)*eq-((a*v)^4)*un
 obtain ⟨U,h⟩:=dv
 rw[h,mul_pow] at eq
 refine ⟨U,md,mul_left_cancel₀ (pow_ne_zero 4 dn) ?_⟩
 linear_combination eq
private theorem uCGS (x y:F[X]):(x+y)^4=x^4+y^4:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,
  <- pow_mul,<- pow_mul]
theorem uAXD (a c M W P V n m H U:F[X]) (μ:F) (mn:μ≠0)
  (m0:M≠0) (md:M.derivative=C μ)
  (fr:P=a*V^4+c*W^4) (grad:(a*c).derivative=W)
  (factor:P*n^12*m^7=a*M^11*H)
  (form:C μ*U^4=a^2*(C μ*(a*c)+W*M)):
  ∃ A:F[X],M^3*A=n^4*m^2*(a*V+W*U) /\
   C μ*A^4=(a*n)^4*(H*m).derivative:=by
 let B:=H*m
 let R:=n^4*m^2*(a*V+W*U)
 have jj:=u9K a c M W P V n m H fr grad factor
 change a^2*M^10*(M*B).derivative=_ at jj
 rw[derivative_mul,md] at jj
 rw[fr] at factor
 have eq:C μ*R^4=(M^3)^4*((a*n)^4*B.derivative):=by
  dsimp only[R]
  rw[mul_pow,mul_pow,uCGS,mul_pow,mul_pow]
  dsimp only[B] at jj ⊢
  linear_combination W^4*n^16*m^8*form-a^2*M*n^4*jj+C μ*a^3*n^4*m*factor +
   (C μ*n^4*m*a^4*M^11*H)*CharTwo.two_eq_zero (R:=F[X])
 have un:C μ*C (μ⁻¹)=(1:F[X]):=by rw[<-map_mul,mul_inv_cancel₀ mn,map_one]
 have dv:M^3∣R:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp
  refine ⟨C (μ⁻¹)*((a*n)^4*B.derivative),?_⟩
  linear_combination C (μ⁻¹)*eq-R^4*un
 obtain ⟨A,h⟩:=dv
 rw[h,mul_pow] at eq
 refine ⟨A,h.symm,mul_left_cancel₀ (pow_ne_zero 4 (pow_ne_zero 3 m0)) ?_⟩
 change (M^3)^4*(C μ*A^4)=(M^3)^4*((a*n)^4*B.derivative)
 linear_combination eq
theorem uAXC (a c M W V n m U A u l:F[X])
  (rel: M^3*A=n^4*m^2*(a*V+W*U)) (grad:(a*c).derivative=W)
  (vp:V=a*l+c*u) (ud:u.derivative=0) (ld:l.derivative=0):
  M^2*(M*A).derivative=n^4*m^2*W*(u+U.derivative):=by
 have wd:W.derivative=0:=by rw[<-grad];exact uAP5 _
 have eq:M^2*(M*A)=n^4*m^2*(a^2*l+a*c*u+W*U):=by
  rw[vp] at rel
  linear_combination rel
 have de:=congrArg derivative eq
 rw[derivative_mul,ur4,zero_mul,zero_add] at de
 conv_rhs at de =>
  rw[derivative_mul,derivative_mul,ur4,uAD3,zero_mul,mul_zero,
   zero_add,zero_mul,zero_add,derivative_add,derivative_add,derivative_mul,derivative_mul,grad,
   derivative_mul,wd,ud,ld,ur4]
 linear_combination de
end ProximityPrize.SubmissionBinaryLower.umy
end
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.umy
open Polynomial ujy uqc
open ubQ (uj9 ujo)
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
private theorem uDL4 (M B A J:F[X]) (μ:F)
  (md:M.derivative=C μ) (je:J=(M*B).derivative):
  C μ*(A*B).derivative=A.derivative*J+(M*A).derivative*B.derivative:=by
 rw[je,derivative_mul,derivative_mul,derivative_mul,md]
 linear_combination -(A.derivative*M*B.derivative)*CharTwo.two_eq_zero (R:=F[X])
private theorem uDL6 (M B A a n m J W r:F[X]) (μ:F) (x:F)
  (mn:μ≠0) (md:M.derivative=C μ) (je:J=(M*B).derivative)
  (jn:J≠0) (wn:W≠0) (M0:M≠0) (an:a≠0) (nn:n≠0) (mm:m≠0)
  (simple:m.rootMultiplicity x<=1)
  (Ae:C μ*A^4=(a*n)^4*B.derivative)
  (der:M^2*(M*A).derivative=n^4*m^2*W*r)
  (grad:a^2*M^10*J=W^5*n^12*m^8)
  (cost:ℕ) (good:cost=0\/(cost=40/\16<=B.rootMultiplicity x))
  (en:(A*B).derivative≠0):
  2*a.rootMultiplicity x+J.rootMultiplicity x+cost<=5*(A*B).derivative.rootMultiplicity x:=by
 have An:A≠0:=by intro e;apply en;rw[e,zero_mul,derivative_zero]
 have cn:C μ≠0:=C_ne_zero.mpr mn
 have bn:B.derivative≠0:=by
  intro e;apply mul_ne_zero cn (pow_ne_zero 4 An)
  rw[Ae,e,mul_zero]
 have val:=congrArg (fun p:F[X]=>p.rootMultiplicity x) grad
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)) jn),
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)) (pow_ne_zero 8 mm)),
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)),
   uiK _ an,uiK _ M0,uiK _ wn,
   uiK _ nn,uiK _ mm] at val
 have ao:=congrArg (fun p:F[X]=>p.rootMultiplicity x) Ae
 rw[rootMultiplicity_mul (mul_ne_zero cn (pow_ne_zero 4 An)),u08 _ mn,
  uiK _ An,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bn),
  uiK _ (mul_ne_zero an nn),rootMultiplicity_mul (mul_ne_zero an nn)] at ao
 have pay:cost=0\/(cost=40/\15<=J.rootMultiplicity x/\15<=B.derivative.rootMultiplicity x):=by
  rcases good with hz|⟨c,hb⟩
  ·exact .inl hz
  have b0:B≠0:=by intro e;rw[e,rootMultiplicity_zero] at hb;omega
  have q:=u6n (M*B) x (by rwa [<-je])
  rw[<-je,rootMultiplicity_mul (mul_ne_zero M0 b0)] at q
  have w:=u6n B x bn
  exact .inr ⟨c,by omega,by omega⟩
 let k:=(2*a.rootMultiplicity x+J.rootMultiplicity x+cost+4)/5
 have l:(X-C x)^k∣A.derivative*J:=by
  by_cases dz:A.derivative=0
  ·rw[dz,zero_mul];exact dvd_zero _
  rw[<-le_rootMultiplicity_iff (mul_ne_zero dz jn),rootMultiplicity_mul (mul_ne_zero dz jn)]
  have dr:=u6n A x dz
  dsimp only[k]
  rcases pay with zero | pay
  case inr => omega
  by_cases ay:a.rootMultiplicity x=1
  ·by_cases nz:n.rootMultiplicity x=0
   ·have jp:0<J.rootMultiplicity x:=by omega
    omega
   omega
  omega
 have z:(X-C x)^k∣(M*A).derivative*B.derivative:=by
  by_cases dz:(M*A).derivative=0
  ·rw[dz,zero_mul];exact dvd_zero _
  have nz:n^4*m^2*W*r≠0:=by rw[<-der];exact mul_ne_zero (pow_ne_zero 2 M0) dz
  have dd:=congrArg (fun p:F[X]=>p.rootMultiplicity x) der
  rw[rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 M0) dz),uiK _ M0,
   rootMultiplicity_mul nz,rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 nn)
     (pow_ne_zero 2 mm)) wn),rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 nn) (pow_ne_zero 2 mm)),
   uiK _ nn,uiK _ mm] at dd
  rw[<-le_rootMultiplicity_iff (mul_ne_zero dz bn),rootMultiplicity_mul (mul_ne_zero dz bn)]
  dsimp only[k]
  omega
 have h:=dvd_add l z
 rw[<-uDL4 M B A J μ md je,<-le_rootMultiplicity_iff (mul_ne_zero cn en),
  rootMultiplicity_mul (mul_ne_zero cn en),u08 _ mn] at h
 dsimp only[k] at h
 omega
theorem uAlz [IsAlgClosed F] (M B A a n m J W r:F[X]) (μ:F)
  (mn:μ≠0) (md:M.derivative=C μ) (je:J=(M*B).derivative)
  (jn:J≠0) (wn:W≠0) (M0:M≠0) (an:a≠0) (nn:n≠0) (mm:m≠0)
  (simple:∀ x,m.rootMultiplicity x<=1)
  (Ae:C μ*A^4=(a*n)^4*B.derivative)
  (der:M^2*(M*A).derivative=n^4*m^2*W*r)
  (grad:a^2*M^10*J=W^5*n^12*m^8)
  (tr:Finset F) (hit:∀ y∈tr,16<=B.rootMultiplicity y)
  (sz:B.natDegree<M.natDegree)
  (space:12*a.natDegree+20*n.natDegree+21*B.natDegree<4*M.natDegree+160*tr.card):
  M^2*A*J=B*(n^4*m^2*W*r):=by
 have flat:(A*B).derivative=0:=by
  by_contra en
  let s:=a.roots.toFinset ∪ J.roots.toFinset ∪ tr
  have hv (x:F) (_:x∈s):=uDL6 M B A a n m J W r μ x mn md je jn wn M0 an nn mm (simple x) Ae der grad
    (if x∈tr then 40 else 0) (by
     split
     ·exact .inr ⟨rfl,hit x (by assumption)⟩
     ·exact .inl rfl) en
  have cost:=Finset.sum_le_sum hv
  have sum:(∑ x∈s,if x∈tr then (40:ℕ) else 0)=tr.card*40:=by
   rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul]
   have f:s.filter (fun x=>x∈tr)=tr:=by ext;simp[s];tauto
   rw[f]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,sum,
   ujo a s (fun _ h=>Finset.mem_union_left _ (Finset.mem_union_left _ h)),
   ujo J s (fun _ h=>Finset.mem_union_left _ (Finset.mem_union_right _ h))] at cost
  have top:=uj9 (A*B).derivative s
  have cn:C μ≠0:=C_ne_zero.mpr mn
  have An:A≠0:=by intro e;apply en;rw[e,zero_mul,derivative_zero]
  have bn:B.derivative≠0:=by
   intro e;apply mul_ne_zero cn (pow_ne_zero 4 An)
   rw[Ae,e,mul_zero]
  have dc:=congrArg natDegree Ae
  rw[natDegree_C_mul mn,natDegree_pow,natDegree_mul (pow_ne_zero 4 (mul_ne_zero an nn)) bn,
   natDegree_pow,natDegree_mul an nn] at dc
  have db:=natDegree_derivative_le B
  have ep:=(natDegree_derivative_le (A*B)).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
  have jd:J.natDegree=M.natDegree+B.derivative.natDegree:=by
   rw[je,derivative_mul,md,add_comm,natDegree_add_eq_left_of_natDegree_lt,natDegree_mul M0 bn]
   rw[natDegree_C_mul mn,natDegree_mul M0 bn]
   omega
  omega
 rw[<-der,je]
 have e:(A*B).derivative=0:=flat
 rw[derivative_mul] at e
 rw[derivative_mul,derivative_mul]
 linear_combination M^3*e-(M^3*B*A.derivative)*CharTwo.two_eq_zero (R:=F[X])
end ProximityPrize.SubmissionBinaryLower.umy
end
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.umy
open Polynomial ujy uqc
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
private theorem low60 (p:F[X]) (x:F) (ne:p≠0) (m:ℕ) (lt:m<=p.rootMultiplicity x):
  (X-C x)^m∣p:=(le_rootMultiplicity_iff ne).mp lt
private theorem uDMM (a c W P V u l:F[X]) (x:F)
  (κ:ℕ) (k:1<=κ) (an:a≠0) (cn:c≠0) (wn:W≠0) (pn:P≠0)
  (fr:P=a*V^4+c*W^4) (vp:V=a*l+c*u)
  (cd:κ<=c.rootMultiplicity x) (ld:(X-C x)^κ∣l)
  (ap:2<=a.rootMultiplicity x) (wd:a.rootMultiplicity x+κ-1<=W.rootMultiplicity x)
  (pp:P.rootMultiplicity x=a.rootMultiplicity x+4*κ):u.eval x≠0:=by
 intro uz
 have up:X-C x∣u:=dvd_iff_isRoot.mpr uz
 have vd:(X-C x)^(κ+1)∣V:=by
  rw[vp]
  apply dvd_add
  ·rw[add_comm,pow_add];exact mul_dvd_mul (low60 a x an 1 (by omega)) ld
  ·rw[pow_succ];exact mul_dvd_mul (low60 c x cn _ cd) up
 let j:=a.rootMultiplicity x+4*κ+1
 have high:(X-C x)^j∣P:=by
  rw[fr]
  apply dvd_add
  ·have v:=(mul_dvd_mul (low60 a x an _ le_rfl) (pow_dvd_pow_of_dvd vd 4))
   rw[<-pow_mul,<-pow_add] at v
   exact (pow_dvd_pow _ (by unfold j;omega)).trans v
  ·have r:=mul_dvd_mul (low60 c x cn _ cd) (pow_dvd_pow_of_dvd (low60 W x wn _ le_rfl) 4)
   rw[<-pow_mul,<-pow_add] at r
   exact (pow_dvd_pow _ (by unfold j;omega)).trans r
 rw[<-le_rootMultiplicity_iff pn] at high
 dsimp only[j] at high
 omega
private theorem uDMJ (a c W M U:F[X]) (x:F) (μ:F)
  (mn:μ≠0) (cn:c≠0) (wn:W≠0) (M0:M≠0) (an:a≠0)
  (form:C μ*U^4=a^2*(C μ*(a*c)+W*M))
  (mp:M.rootMultiplicity x=1) (ap:2<=a.rootMultiplicity x)
  (cp:1<=c.rootMultiplicity x) (wp:2<=W.rootMultiplicity x):U.derivative.eval x=0:=by
 by_cases uz:U=0
 ·rw[uz,derivative_zero,eval_zero]
 have dv:(X-C x)^5∣C μ*U^4:=by
  rw[form,show 5=2*2+1 by decide,pow_add,pow_mul]
  refine mul_dvd_mul (pow_dvd_pow_of_dvd (low60 a x an _ ap) 2) (dvd_add ?_ ?_)
  ·exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (low60 c x cn _ cp) _) _
  ·exact dvd_mul_of_dvd_right (low60 M x M0 1 mp.ge) _
 rw[<-le_rootMultiplicity_iff (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 uz)),
  rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 uz)),
  uiK _ uz,u08 μ mn] at dv
 obtain ⟨b,hb⟩:=low60 U x uz 2 (by omega)
 rw[hb,derivative_mul,ur4,zero_mul,zero_add,eval_mul,eval_pow,eval_sub,
  eval_X,eval_C,sub_self,zero_pow (by decide:2≠0),zero_mul]
theorem uDMD [IsAlgClosed F] (a c W M P V u l n m H d v:F[X]) (μ:F) (x:F)
  (mn:μ≠0) (dn:d≠0) (an:a≠0) (cn:c≠0) (wn:W≠0) (pn:P≠0)
  (M0:M≠0) (nn:n≠0) (mm:m≠0) (hn:H≠0) (simple:∀ y,m.rootMultiplicity y<=1)
  (normal:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4))
  (fr:P=a*V^4+c*W^4) (grad:(a*c).derivative=W)
  (factor:P*n^12*m^7=a*M^11*H)
  (vp:V=a*l+c*u) (ud:u.derivative=0) (ld:l.derivative=0)
  (tr:Finset F) (hit:∀ y∈tr,16<=(H*m).rootMultiplicity y)
  (sz:(H*m).natDegree<M.natDegree)
  (space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*tr.card)
  (mp:M.rootMultiplicity x=1) (np:n.rootMultiplicity x=0)
  (bp:H.rootMultiplicity x+m.rootMultiplicity x=1)
  (κ:ℕ) (kt:κ+2*m.rootMultiplicity x=3)
  (cd:κ<=c.rootMultiplicity x) (lp:(X-C x)^κ∣l)
  (wd:a.rootMultiplicity x+κ-1<=W.rootMultiplicity x)
  (pp:P.rootMultiplicity x=a.rootMultiplicity x+4*κ):
  a.rootMultiplicity x<=1:=by
 by_contra! h
 have sm:=simple x
 obtain ⟨U,md,form⟩:=uAXB a c M W d v μ mn wn dn grad normal
 obtain ⟨A,rel,ae⟩:=uAXD a c M W P V n m H U μ mn M0 md fr grad factor form
 have dl:=uAXC a c M W V n m U A u l rel grad vp ud ld
 let B:=H*m
 let J:=(M*B).derivative
 have b0:B≠0:=mul_ne_zero hn mm
 have bo:B.rootMultiplicity x=1:=by rw[show B=H*m from rfl,rootMultiplicity_mul b0,bp]
 have bx:B.derivative.eval x≠0:=uAQH B x b0 bo
 have bd:B.derivative≠0:=fun e=>bx (by rw[e,eval_zero])
 have an0:A≠0:=by
  intro e
  apply mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bd
  rw[<-ae,e,zero_pow (by decide:4≠0),mul_zero]
 have jg:a^2*M^10*J=W^5*n^12*m^8:=u9K a c M W P V n m H fr grad factor
 have nn0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)) (pow_ne_zero 8 mm)
 have jn:J≠0:=fun e=>nn0 (by rw[<-jg,e,mul_zero])
 have ev:=uAlz M B A a n m J W (u+U.derivative) μ mn md rfl jn wn M0 an nn mm simple ae dl jg tr hit sz space
 have uv:=uDMM a c W P V u l x κ (by omega) an cn wn pn fr vp cd lp h wd pp
 have Uv:=uDMJ a c W M U x μ mn cn wn M0 an form mp h (by omega) (by omega)
 have rv:(u+U.derivative).eval x≠0:=by rw[eval_add,Uv,add_zero];exact uv
 have rn:u+U.derivative≠0:=fun e=>rv (by rw[e,eval_zero])
 have w0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 4 nn) (pow_ne_zero 2 mm)) wn
 have eq:=congrArg (fun p:F[X]=>p.rootMultiplicity x) ev
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 M0) an0) jn),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 M0) an0),uiK _ M0,
  rootMultiplicity_mul (mul_ne_zero b0 (mul_ne_zero w0 rn)),rootMultiplicity_mul (mul_ne_zero w0 rn),
  rootMultiplicity_mul w0,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 nn) (pow_ne_zero 2 mm)),
  uiK _ nn,uiK _ mm,rootMultiplicity_eq_zero rv,mp,np,bo] at eq
 have ao:=congrArg (fun p:F[X]=>p.rootMultiplicity x) ae
 rw[rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 an0)),
  u08 _ mn,uiK _ an0,
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bd),
  uiK _ (mul_ne_zero an nn),rootMultiplicity_mul (mul_ne_zero an nn),
  rootMultiplicity_eq_zero bx,np] at ao
 have jo:=congrArg (fun p:F[X]=>p.rootMultiplicity x) jg
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)) jn),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)),
  rootMultiplicity_mul nn0,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)),
  uiK _ an,uiK _ M0,uiK _ wn,
  uiK _ nn,uiK _ mm,np,mp] at jo
 omega
end ProximityPrize.SubmissionBinaryLower.umy
end UnitZSimple60
section UnitZMiss63
section EarlierProof
section
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucn
open ubY ubY.ubN ubY.ubh
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
open ujy
variable {F:Type} [Field F] [CharP F 2]
theorem uDIP [IsAlgClosed F] (a c W M P V u l n m H d v:F[X]) (μ:F) (x:F)
  (mn:μ≠0) (dn:d≠0) (an:a≠0) (cn:c≠0) (wn:W≠0) (pn:P≠0)
  (M0:M≠0) (nn:n≠0) (mm:m≠0) (hn:H≠0) (simple:∀ y,m.rootMultiplicity y<=1)
  (normal:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4))
  (fr:P=a*V^4+c*W^4) (grad:(a*c).derivative=W)
  (factor:P*n^12*m^7=a*M^11*H)
  (vp:V=a*l+c*u) (ud:u.derivative=0) (ld:l.derivative=0)
  (tr:Finset F) (hit:∀ y∈tr,16<=(H*m).rootMultiplicity y)
  (sz:(H*m).natDegree<M.natDegree)
  (space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*tr.card)
  (np:n.eval x≠0) (bp:(H*m).eval x=0) (db:(H*m).derivative.eval x≠0):
  M.eval x=0:=by
 by_contra hx
 obtain ⟨U,md,form⟩:=uAXB a c M W d v μ mn wn dn grad normal
 obtain ⟨A,rel,ae⟩:=uAXD a c M W P V n m H U μ mn M0 md fr grad factor form
 have dl:=uAXC a c M W V n m U A u l rel grad vp ud ld
 let B:=H*m
 let J:=(M*B).derivative
 have b0:B≠0:=mul_ne_zero hn mm
 have bx:B.derivative.eval x≠0:=db
 have bd:B.derivative≠0:=fun e=>bx (by rw[e,eval_zero])
 have an0:A≠0:=by
  intro e
  apply mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bd
  rw[<-ae,e,zero_pow (by decide:4≠0),mul_zero]
 have jg:a^2*M^10*J=W^5*n^12*m^8:=u9K a c M W P V n m H fr grad factor
 have nn0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)) (pow_ne_zero 8 mm)
 have jn:J≠0:=fun e=>nn0 (by rw[<-jg,e,mul_zero])
 have ev:=uAlz M B A a n m J W (u+U.derivative) μ mn md rfl jn wn M0 an nn mm simple ae dl jg tr hit sz space
 have jx:J.eval x≠0:=by
  unfold J
  rw[derivative_mul,eval_add,eval_mul,show B.eval x=0 from bp,mul_zero,zero_add,eval_mul]
  exact mul_ne_zero hx bx
 have ag:A.eval x=0:=by
  have e:=congrArg (eval x) ev
  simp only [eval_mul,eval_pow,show B.eval x=0 from bp,zero_mul] at e
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right jx)).resolve_left (pow_ne_zero _ hx)
 have ax:a.eval x=0:=by
  have e:=congrArg (eval x) ae
  rw[eval_mul,eval_pow,ag,zero_pow (by decide:4≠0),mul_zero,eval_mul,eval_pow,eval_mul] at e
  exact (mul_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e.symm).resolve_right bx))).resolve_right np
 have pos:0<a.rootMultiplicity x:=(rootMultiplicity_pos an).mpr ax
 have jo:=congrArg (fun p:F[X]=>p.rootMultiplicity x) jg
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)) jn),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)),
  uiK _ an,uiK _ M0,
  rootMultiplicity_mul nn0,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)),
  uiK _ wn,uiK _ nn,uiK _ mm,
  rootMultiplicity_eq_zero hx,rootMultiplicity_eq_zero jx] at jo
 have d:=u6n (a*c) x (grad.symm ▸ wn)
 rw[grad,rootMultiplicity_mul (mul_ne_zero an cn)] at d
 omega
theorem uCan {D:ubN} (S:ubh D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1<=h+2097176)
  (small:D.n1+h<=424000) (room:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3)
  (triples:(ufV D 3).card=D.n3) (hit:∀ x∈ufV D 3,16<=H.rootMultiplicity x)
  (x:L) (bp:(H*uhp (ufV D 1)).eval x=0)
  (db:(H*uhp (ufV D 1)).derivative.eval x≠0):
  (Ndom.map ι).eval x=0:=by
 by_contra hx
 have none:∀i:I,ι (BinaryIRSProfile.domain i)≠x:=by
  intro j hj
  apply hx
  rw[<- hj]
  apply (rootMultiplicity_pos z43_mn).mp
  rw[uup]
  decide
 let i:I:=Classical.arbitrary I
 have hmap_ne:∀ p:K[X],p≠0 -> p.map ι≠0 :=
  fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hCne:(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι≠0 :=
  hmap_ne _ (uoi S mid (D.y i)).2.2.2.1
 obtain ⟨μ,_,_,mn,_,_,_,nform⟩:=u9L S mid R T normal
 obtain ⟨d,v,dn,form⟩:=nform (D.y i)
 obtain ⟨_,grad,wn,_,_,res⟩:=uoi S mid (D.y i)
 let c:=(D.gj 0+D.gj 2*C (D.y i^4)).map ι
 let a:=(D.gj 2).map ι
 let u:=((D.A0sh (D.y i) 2).comp (X^2)).map ι
 let l:=((D.A0sh (D.y i) 0).comp (X^2)).map ι
 let M:=Ndom.map ι
 let W:=(D.gj 2*D.gj 0).derivative.map ι
 let n:=uhp (ufV D 0)
 let m:=uhp (ufV D 1)
 have nn:n≠0:=ulM _
 have mm:m≠0:=ulM _
 have md:∀ x,m.rootMultiplicity x<=1:=by intro x;unfold m;rw[uqa];split<;>omega
 have m0:ι μ≠0:=fun t=>mn (ι.injective (t.trans (map_zero ι).symm))
 have ff:C (ι μ)*(a*c*(d.map ι)^4)=W*M*(d.map ι)^4+C (ι μ)*(a^2*(v.map ι)^4):=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,M]
   using congrArg (Polynomial.map ι) form
 have rr:D.ResY.map ι=a*(a*l+c*u)^4+c*W^4:=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,l,u]
   using congrArg (Polynomial.map ι) res
 have gg:(a*c).derivative=W:=by
  unfold a c W
  rw[<-Polynomial.map_mul,derivative_map,grad]
 have du:u.derivative=0:=by unfold u;rw[derivative_map,uwl,Polynomial.map_zero]
 have dl:l.derivative=0:=by unfold l;rw[derivative_map,uwl,Polynomial.map_zero]
 have bz0:(H*m).natDegree<M.natDegree:=by
  unfold m M
  rw[natDegree_mul hn mm,urI,utz,z43_M]
  have ff:=u5z D hn eq
  omega
 have hits (x:L) (hx:x∈ufV D 3):16<=(H*m).rootMultiplicity x:=by
  rw[rootMultiplicity_mul (mul_ne_zero hn mm)]
  exact (hit x hx).trans (Nat.le_add_right _ _)
 have space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*(ufV D 3).card:=by
  rw[triples]
  unfold n m M a
  rw[natDegree_mul hn mm,urI,urI,u3S,utz,z43_M]
  have aa:=z43_t D
  have ff:=u5z D hn eq
  omega
 have np:n.eval x≠0:=by
  intro hx'
  have pos:0<n.rootMultiplicity x:=(rootMultiplicity_pos nn).mpr hx'
  unfold n at pos
  rw[uqa,ite_eq_right (u5y none D 0)] at pos
  omega
 apply hx
 exact uDIP a c W M (D.ResY.map ι) (a*l+c*u) u l n m H (d.map ι) (v.map ι) (ι μ)
  x m0 (hmap_ne d dn) (z43_an D) hCne (hmap_ne _ wn) (z43_fn D) z43_mn nn mm hn
  md ff rr gg eq rfl du dl _ hits bz0 space np bp db
end ProximityPrize.SubmissionBinaryLower.umy
end
end EarlierProof
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ujy
open Polynomial ucw ucG ufC
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
def uAQy (L:Type) [Field L] [CharP L 2] : Prop :=
 ∀ {S:Source L} {η:BF64 →+* L} {p:L[X]} (f:uARU S η p) {R:Finset L},
   Joint S R -> 4*R.card<=512+3*S.U.natDegree /\ 5*R.card<=1024+3*S.U.natDegree /\ 6*R.card<=1536+3*S.U.natDegree
theorem uCDL [IsAlgClosed F] (price:uAQy F) (η:BF64 →+* F) (M B J D:F[X]) (μ:F)
  (eq:M=linear η low6+(linear η high6)^(2^8))
  (deg:M.natDegree=2097152) (jn:J≠0) (mn:M≠0) (nn:μ≠0)
  (h:ℕ) (s R:Finset F)
  (triples exc:Finset F) (sep:Disjoint s exc) (dis:Disjoint (s ∪ exc) triples)
  (outside:Finset F) (away:Disjoint ((s ∪ exc) ∪ triples) outside)
  (hit4: ∀ x∈outside,4<=B.rootMultiplicity x)
  (bn:B≠0) (derB:D=B.derivative) (hit3: ∀ x∈triples,16<= B.rootMultiplicity x)
  (bd:B.natDegree<= s.card+h)
  (small:s.card+h <=424000)
  (der:D.derivative=0)
  (id:J=M*D+C μ*B) (zero: ∀ i,i<8->hasseD (2^i) J D=0)
  (hit: ∀ x∈R,M.eval x=0/\B.eval x=0/\D.eval x≠0)
  (dirty: ∀ x∈s,x∉R->4<=B.rootMultiplicity x)
  (simple:∀ x,B.eval x=0->D.eval x≠0->M.eval x=0)
  (domain:∀ x∈(s ∪ exc) ∪ triples,M.eval x=0)
  (first: ∀ x∈s ∪ exc,x∉R->B.eval x=0/\D.eval x=0):
  R.card=0 \/
   (s.card+2*exc.card+16*triples.card+2*outside.card<=512+h /\
    2*s.card+2*exc.card+16*triples.card+2*outside.card<=1024+h /\
    3*s.card+2*exc.card+16*triples.card+2*outside.card<=1536+h):=by
 by_cases empty:R.card=0
 ·omega
 obtain ⟨x,hx⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
 have dn:D≠0:=by intro n;apply (hit _ hx).2.2;rw[n,eval_zero]
 obtain ⟨S,p,g,f,gn,hj,hd,dy⟩:=uCWd η M B J D μ eq deg dn jn mn nn (bd.trans small) id zero
 have joint:Joint S R:=by
  intro y hy
  obtain ⟨m,b,d⟩:=hit y hy
  have j:J.eval y=0:=by rw[id,eval_add,eval_mul,eval_mul,m,b,zero_mul,mul_zero,add_zero]
  rw[hd,eval_mul,eval_pow] at d
  have ge:=(mul_ne_zero_iff.mp d).1
  have en:S.e.eval y≠0:=by intro n;apply d;rw[n,zero_pow (by decide:(2:ℕ)^8≠0),mul_zero]
  rw[hj,eval_mul,eval_pow] at j
  have j0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp j).resolve_left ge)
  have hs:S.U=M*S.e^(2^8)+S.J^(2^8):=by
   rw[eq,f.ej,f.eu,f.len,show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,mul_pow]
   linear_combination -((linear η high6)^(2^8)*S.e^(2^8))*CharTwo.two_eq_zero (R:=F[X])
  exact ⟨j0,by rw[hs,eval_add,eval_mul,eval_pow,eval_pow,m,j0,zero_mul,
   zero_pow (by decide:(2:ℕ)^8≠0),add_zero],en⟩
 have gd:g.derivative=0:=by
  have ep:S.e^(2^8)≠0:=by
   intro ez
   exact dn (by rw[hd,ez,mul_zero])
  have pd:(S.e^(2^8)).derivative=0:=by
   rw[derivative_pow]
   have cast:((2^8:ℕ):F)=0:=by rw[Nat.cast_pow,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_pow (by decide:(8:ℕ)≠0)]
   rw[cast,C_0,zero_mul,zero_mul]
  rw[hd,derivative_mul,pd,mul_zero,add_zero] at der
  exact (mul_eq_zero.mp der).resolve_right ep
 have lost (y:F) (hy:y∈(s ∪ exc) \ R):0< g.rootMultiplicity y:=by
  obtain ⟨ins,out⟩:=Finset.mem_sdiff.mp hy
  obtain ⟨b,d⟩:=first y ins out
  have j:J.eval y=0:=by rw[id,eval_add,eval_mul,eval_mul,d,b,mul_zero,mul_zero,add_zero]
  apply (rootMultiplicity_pos gn).mpr
  by_contra ng
  change g.eval y≠0 at ng
  rw[hj,eval_mul,eval_pow] at j
  rw[hd,eval_mul,eval_pow] at d
  have j0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp j).resolve_left ng)
  have e0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp d).resolve_left ng)
  obtain ⟨u,v,w⟩:=f.red
  have t:=congrArg (eval y) w
  simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at t
  exact zero_ne_one t
 have lost2 (y:F) (hy:y∈(s ∪ exc) \ R):2<= g.rootMultiplicity y:=by
  have gv:g.IsRoot y:=(rootMultiplicity_pos gn).mp (lost y hy)
  obtain ⟨q,hq⟩:=dvd_iff_isRoot.mpr gv
  have qv:=congrArg (eval y) gd
  rw[hq,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
   eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,eval_zero] at qv
  rw[le_rootMultiplicity_iff gn,_root_.sq,hq]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr qv)
 have deep (y:F) (k:ℕ) (hy:k+1<=B.rootMultiplicity y):k<=g.rootMultiplicity y:=by
  have lowD:k<=D.rootMultiplicity y:=by
   rw[derB]
   have d':=u6n B y (by rwa [<- derB])
   omega
  have lowJ:k<=J.rootMultiplicity y:=by
   rw[le_rootMultiplicity_iff jn,id]
   exact dvd_add (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff dn).mp lowD) _)
    (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff bn).mp (by omega)) _)
  by_contra ng
  have e0:S.e.eval y=0:=by
   by_contra nz
   have ed:(S.e^(2^8)).rootMultiplicity y=0:=by
    by_contra! h
    have r:=(rootMultiplicity_pos (pow_ne_zero _ f.en)).mp (Nat.pos_of_ne_zero h)
    exact pow_ne_zero _ nz (by simpa only [eval_pow] using (show (S.e^(2^8)).eval y=0 from r))
   rw[hd,rootMultiplicity_mul (show g*S.e^(2^8)≠0 by rwa [<- hd]),ed] at lowD
   omega
  have j0:S.J.eval y=0:=by
   by_contra nz
   have ed:(S.J^(2^8)).rootMultiplicity y=0:=by
    by_contra! h
    have r:=(rootMultiplicity_pos (pow_ne_zero _ f.jn)).mp (Nat.pos_of_ne_zero h)
    exact pow_ne_zero _ nz (by simpa only [eval_pow] using (show (S.J^(2^8)).eval y=0 from r))
   rw[hj,rootMultiplicity_mul (show g*S.J^(2^8)≠0 by rwa [<- hj]),ed] at lowJ
   omega
  obtain ⟨u,v,w⟩:=f.red
  have t:=congrArg (eval y) w
  simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at t
  exact zero_ne_one t
 have even60 (y:F):g.rootMultiplicity y%2=0:=by
  by_contra ne
  exact (uAcz g y gn (by omega)).1 gd
 have highloss (y:F) (hy:y∈triples):16<=g.rootMultiplicity y:=by
  have r:=deep y 15 (hit3 y hy)
  have:=even60 y
  omega
 have awayloss (y:F) (hy:y∈outside):4<=g.rootMultiplicity y:=by
  have r:=deep y 3 (hit4 y hy)
  have:=even60 y
  omega
 have plus (y:F) (hy:y∈(s ∪ exc) \ R):
   2+(if y∈s then 2 else 0)<=g.rootMultiplicity y:=by
  split
  next hh=>
   have r:=deep y 3 (dirty y hh (Finset.mem_sdiff.mp hy).2)
   have:=even60 y
   omega
  next=>exact lost2 y hy
 have dis3:Disjoint ((s ∪ exc) \ R) triples:=
  Finset.disjoint_left.mpr fun _ hy ht=> Finset.disjoint_left.mp dis (Finset.mem_sdiff.mp hy).1 ht
 let U:=S.U.roots.toFinset
 let T:=U.filter (fun x=> M.eval x=0)
 have uc:U.card=S.U.natDegree:=by
  unfold U
  rw[Multiset.toFinset_card_of_nodup (nodup_roots (umz.sep62 η f)),
   IsAlgClosed.card_roots_eq_natDegree]
 have uz (x:F) (hx:x∈U):S.U.eval x=0:=
  (mem_roots f.un).mp (Multiset.mem_toFinset.mp hx)
 have hs:S.U=M*S.e^(2^8)+S.J^(2^8):=by
  rw[eq,f.ej,f.eu,f.len,show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,mul_pow]
  linear_combination -((linear η high6)^(2^8)*S.e^(2^8))*CharTwo.two_eq_zero (R:=F[X])
 have ext:Joint S T:=by
  intro x hx
  obtain ⟨mem,me⟩:=Finset.mem_filter.mp hx
  have ue:=uz x mem
  have jx:S.J.eval x=0:=by
   rw[hs,eval_add,eval_mul,me,zero_mul,zero_add,eval_pow] at ue
   exact eq_zero_of_pow_eq_zero ue
  refine ⟨jx,ue,?_⟩
  intro ex
  obtain ⟨a,b,h⟩:=f.red
  have z:=congrArg (eval x) h
  simp only[eval_add,eval_mul,jx,ex,mul_zero,add_zero,eval_one] at z
  exact zero_ne_one z
 have inc:R⊆T:=by
  intro x hx
  exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots f.un).mpr (joint x hx).2.1),(hit x hx).1⟩
 have tr:=Finset.card_le_card inc
 have ts:T⊆U:=Finset.filter_subset _ _
 have miss:(U \ T).card=S.U.natDegree-T.card:=by
  rw[Finset.card_sdiff_of_subset ts,uc]
 have us:=Finset.card_le_card ts
 have bz (x:F) (hx:x∈U):B.eval x=0:=by
  apply (mul_eq_zero.mp (show μ*B.eval x=0 from ?_)).resolve_left nn
  have z:=congrArg (eval x) id
  have e:=uz x hx
  rw[hs,eval_add,eval_mul,eval_pow,eval_pow] at e
  rw[hj,hd,eval_mul,eval_pow,eval_add,eval_mul,eval_mul,eval_pow,eval_mul,eval_C] at z
  linear_combination -z+g.eval x*e-(M.eval x*g.eval x*S.e.eval x^(2^8))*CharTwo.two_eq_zero (R:=F)
 have extra (x:F) (hx:x∈U \ T):2<=g.rootMultiplicity x:=by
  obtain ⟨mem,miss⟩:=Finset.mem_sdiff.mp hx
  have ne:M.eval x≠0:=fun e=>miss (Finset.mem_filter.mpr ⟨mem,e⟩)
  have dx:D.eval x=0:=by by_contra bad;exact ne (simple x (bz x mem) bad)
  have jx:J.eval x=0:=by rw[id,eval_add,eval_mul,eval_mul,dx,bz x mem,mul_zero,mul_zero,add_zero]
  have pos:0<g.rootMultiplicity x:=by
   apply (rootMultiplicity_pos gn).mpr
   by_contra neg
   rw[hj,eval_mul,eval_pow] at jx
   rw[hd,eval_mul,eval_pow] at dx
   have e0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp dx).resolve_left neg)
   have j0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp jx).resolve_left neg)
   obtain ⟨a,b,r⟩:=f.red
   have z:=congrArg (eval x) r
   simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at z
   exact zero_ne_one z
  have:=even60 x
  omega
 let V:=U \ T
 have dis4:Disjoint (((s ∪ exc) \ R) ∪ triples) (outside ∪ V):=by
  refine Disjoint.mono_left (Finset.union_subset_union Finset.sdiff_subset (Finset.Subset.refl _)) ?_
  apply Finset.disjoint_union_right.mpr
  refine ⟨away,Finset.disjoint_left.mpr ?_⟩
  intro x hx hm
  obtain ⟨a,b⟩:=Finset.mem_sdiff.mp hm
  exact b (Finset.mem_filter.mpr ⟨a,domain x hx⟩)
 have aux (x:F) (hx:x∈outside ∪ V):
   2+(if x∈outside ∩ V then 2 else 0)<=g.rootMultiplicity x:=by
  by_cases a:x∈outside
  ·have:=awayloss x a;split<;>omega
  have:=extra x ((Finset.mem_union.mp hx).resolve_left a)
  simp [a,this]
 have total:=uj9 g ((((s ∪ exc) \ R) ∪ triples) ∪ (outside ∪ V))
 rw[Finset.sum_union dis4,Finset.sum_union dis3] at total
 have inter:=Finset.card_le_card (show R ∩ (s ∪ exc) ⊆ R from Finset.inter_subset_left)
 have more:=(Nat.add_le_add (Nat.add_le_add (Finset.sum_le_sum plus) (Finset.sum_le_sum highloss))
    (Finset.sum_le_sum aux)).trans total
 simp only[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,<-Finset.sum_filter] at more
 have eq1:((s ∪ exc) \ R).filter (fun y=>y∈s)=s \ R:=by ext;simp;tauto
 have eq2:(outside ∪ V).filter (fun x=>x∈outside ∩ V)=outside ∩ V:=by ext;simp;tauto
 rw[eq1,eq2,Finset.card_sdiff,Finset.card_sdiff,Finset.card_union_of_disjoint sep] at more
 have both:=Finset.card_union_add_card_inter outside V
 change V.card=S.U.natDegree-T.card at miss
 have inter2:=Finset.card_le_card (show R ∩ s ⊆ R from Finset.inter_subset_left)
 have inter3:=Finset.card_le_card (show R ∩ s ⊆ s from Finset.inter_subset_right)
 obtain ⟨tiny,low,high⟩:=price f ext
 right
 clear * - more inter inter2 inter3 tr tiny low high dy both miss uc us bd
 omega
end
end ProximityPrize.SubmissionBinaryLower.ujy
end
end UnitZMiss63
section UnitZGlobal60
section
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucn
open ubY ubY.ubN ubY.ubh
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
theorem uDL5 {D:ubN} (S:ubh D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1<=h+2097176)
  (small:D.n1+h<=424000) (room:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3)
  (triples:(ufV D 3).card=D.n3) (hit:∀ x∈ufV D 3,16<=H.rootMultiplicity x)
  (i:I)
  (case1:(D.k i=1/\H.rootMultiplicity (ufu i)=0)\/
    (D.k i=2/\H.rootMultiplicity (ufu i)=1)):
  ((D.gj 2).map ι).rootMultiplicity (ufu i)<=1 /\
    (D.k i=2->((D.gj 2).map ι).rootMultiplicity (ufu i)=0):=by
 have hmap_ne:∀ p:K[X],p≠0 -> p.map ι≠0 :=
  fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hu:=u1L S mid R T normal (D.y i) (ufu i)
 dsimp only at hu
 have hM:(Ndom.map ι).rootMultiplicity (ufu i)=1:=uup i
 rw[hM,mul_one] at hu
 obtain ⟨hmod,hm_ge,h1,hform⟩:=hu
 have hnode:ufu i=ι (BinaryIRSProfile.domain i):=rfl
 have hL:(X-C (ufu i)) ^ (2*D.k i)∣((D.A0sh (D.y i) 0).comp (X ^ 2)).map ι:=by
  rw[hnode]
  simpa only [Fin.val_zero,Nat.sub_zero] using
   u8D (D.upQ i 0).1
 have hB:(X-C (ufu i)) ^ (2*(D.k i-2))∣((D.A0sh (D.y i) 2).comp (X ^ 2)).map ι :=
  u8D (D.upQ i 2).1
 have hord:=uABS S mid (D.y i) (ufu i) (2*D.k i) (2*(D.k i-2)) hL hB
 have hC_dvd:(X-C (ufu i)) ^ (2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι:=by
  have hrec:=u2U D mid i
  have heq:D.gj 2*C (D.y i) ^ 4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i) ^ 4):=by
   rw[<- map_pow]; ring
  rw[heq] at hrec
  have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
  rw[hnode]
  simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
   Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
 have hCne:(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι≠0 :=
  hmap_ne _ (uoi S mid (D.y i)).2.2.2.1
 have hCge:2*D.k i-1<=((D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι).rootMultiplicity (ufu i) :=
  (Polynomial.le_rootMultiplicity_iff hCne).mpr hC_dvd
 obtain ⟨μ,_,_,mn,_,_,_,nform⟩:=u9L S mid R T normal
 obtain ⟨d,v,dn,form⟩:=nform (D.y i)
 obtain ⟨_,grad,wn,_,_,res⟩:=uoi S mid (D.y i)
 let c:=(D.gj 0+D.gj 2*C (D.y i^4)).map ι
 let a:=(D.gj 2).map ι
 let u:=((D.A0sh (D.y i) 2).comp (X^2)).map ι
 let l:=((D.A0sh (D.y i) 0).comp (X^2)).map ι
 let M:=Ndom.map ι
 let W:=(D.gj 2*D.gj 0).derivative.map ι
 let n:=uhp (ufV D 0)
 let m:=uhp (ufV D 1)
 have nn:n≠0:=ulM _
 have mm:m≠0:=ulM _
 have md:∀ x,m.rootMultiplicity x<=1:=by intro x;unfold m;rw[uqa];split<;>omega
 have m0:ι μ≠0:=fun t=>mn (ι.injective (t.trans (map_zero ι).symm))
 have ff:C (ι μ)*(a*c*(d.map ι)^4)=W*M*(d.map ι)^4+C (ι μ)*(a^2*(v.map ι)^4):=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,M]
   using congrArg (Polynomial.map ι) form
 have rr:D.ResY.map ι=a*(a*l+c*u)^4+c*W^4:=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,l,u]
   using congrArg (Polynomial.map ι) res
 have gg:(a*c).derivative=W:=by
  unfold a c W
  rw[<-Polynomial.map_mul,derivative_map,grad]
 have du:u.derivative=0:=by unfold u;rw[derivative_map,uwl,Polynomial.map_zero]
 have dl:l.derivative=0:=by unfold l;rw[derivative_map,uwl,Polynomial.map_zero]
 have bz0:(H*m).natDegree<M.natDegree:=by
  unfold m M
  rw[natDegree_mul hn mm,urI,utz,z43_M]
  have ff:=u5z D hn eq
  omega
 have hits (x:L) (hx:x∈ufV D 3):16<=(H*m).rootMultiplicity x:=by
  rw[rootMultiplicity_mul (mul_ne_zero hn mm)]
  exact (hit x hx).trans (Nat.le_add_right _ _)
 have space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*(ufV D 3).card:=by
  rw[triples]
  unfold n m M a
  rw[natDegree_mul hn mm,urI,urI,u3S,utz,z43_M]
  have aa:=z43_t D
  have ff:=u5z D hn eq
  omega
 have r:=uACl D hn eq i
 have nz:n.rootMultiplicity (ufu i)=0:=by
  unfold n
  rw[uxS,ite_eq_right (by omega)]
 have bz:H.rootMultiplicity (ufu i)+m.rootMultiplicity (ufu i)=1:=by
  unfold m;rw[uxS];split<;>lia
 have kt:2*D.k i-1+2*m.rootMultiplicity (ufu i)=3:=by
  unfold m;rw[uxS];split<;>lia
 have pp:(D.ResY.map ι).rootMultiplicity (ufu i)=a.rootMultiplicity (ufu i)+4*(2*D.k i-1):=by
  unfold a;split_ifs at r<;>omega
 have aa:=uDMD a c W M (D.ResY.map ι) (a*l+c*u) u l n m H (d.map ι) (v.map ι) (ι μ)
  (ufu i) m0 (hmap_ne d dn) (z43_an D) hCne (hmap_ne _ wn) (z43_fn D) z43_mn nn mm hn
  md ff rr gg eq rfl du dl _ hits bz0 space hM nz bz _ kt hCge
  ((pow_dvd_pow _ (Nat.sub_le _ _)).trans hL) (by unfold a W;lia) pp
 refine ⟨aa,?_⟩
 intro hk
 unfold a at aa pp
 rw[hk] at hord pp hCge
 lia
end ProximityPrize.SubmissionBinaryLower.umy
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ujy
open Polynomial ucw ucG ufC
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open umy
private theorem bad60 (j k:ℕ) (lo:5<=k) (hi:k<8) (dj:2^k∣j) (cl:uACn 1 j):2^k+64<=j:=by
 obtain ⟨_,w,_,e,g,_⟩:=cl
 interval_cases k<;>norm_num at dj ⊢<;>omega
end
end ProximityPrize.SubmissionBinaryLower.ujy
end
namespace ProximityPrize.SubmissionBinaryLower.ujy
open umy ucw
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucn
open ubY ubY.ubN ubY.ubh
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
noncomputable def uAXG (D:ubN) (H:L[X]):Finset L:=
 let B:=H*uhp (ufV D 1)
 (Finset.univ.map ufu).filter (fun x=> B.eval x=0/\B.derivative.eval x≠0)
theorem uD2A {D:ubN} (S:ubh D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (outside:Finset L) (common: ∀ x∈outside,(∀ i:I,ι (BinaryIRSProfile.domain i)≠x) /\
   ((D.gj 2).map ι).eval x=0/\((D.gj 0).map ι).eval x=0):
  ((∑ i,H.rootMultiplicity (ufu i))+4*outside.card<= H.natDegree) /\
  (∀ x∈outside,4<=H.rootMultiplicity x):=by
 let nodes:=Finset.univ.map ufu
 have dis:Disjoint nodes outside:=by
  refine Finset.disjoint_left.mpr ?_
  intro x h hx
  obtain ⟨i,_,hi⟩:=Finset.mem_map.mp h
  exact (common x hx).1 i hi
 have credit (x:L) (hx:x∈outside):4<= H.rootMultiplicity x:=by
  obtain ⟨away,ax,cx⟩:=common x hx
  have away': ∀ i,ufu i≠x:=away
  have e:=uAnc D hn eq x
  rw[u5P x away,ite_eq_right (u5y away' D 0),
    ite_eq_right (u5y away' D 1),mul_zero,add_zero,add_zero,add_zero] at e
  have u:=u1L S mid R T normal 0 x
  dsimp only at u
  have l:=uABS S mid 0 x 0 0 (by simp) (by simp)
  simp only[mul_zero,add_zero] at l
  have an:=(Polynomial.map_ne_zero_iff ι.injective).mpr D.ucc
  have cn:=(Polynomial.map_ne_zero_iff ι.injective).mpr
   (uoi S mid 0).2.2.2.1
  have ap:=(rootMultiplicity_pos an).mpr (show ((D.gj 2).map ι).IsRoot x from ax)
  have cp:0<((D.gj 0+D.gj 2*C ((0:K)^4)).map ι).rootMultiplicity x:=by
   apply (rootMultiplicity_pos cn).mpr
   simpa [Polynomial.IsRoot] using cx
  have w:=u.2.1
  omega
 refine ⟨?_,credit⟩
 have hits:=Finset.sum_le_sum credit
 rw[Finset.sum_const,smul_eq_mul] at hits
 have d:=uj9 H (nodes ∪ outside)
 rw[Finset.sum_union dis] at d
 unfold nodes at d
 rw[Finset.sum_map] at d
 omega
private theorem uAtH {F:Type*} [Field F] [CharP F 2] (p:F[X]) (x:F) (pn:p≠0)
  (odd:p.rootMultiplicity x%2=1):
  p.derivative≠0/\p.derivative.rootMultiplicity x+1=p.rootMultiplicity x:=by
 let m:=p.rootMultiplicity x
 let ell:=Polynomial.X-C x
 obtain ⟨g,e,gd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn x
 have gn:g.eval x≠0:=fun z=> gd (dvd_iff_isRoot.mpr z)
 have mc:(m:F)≠0:=by
  intro zero
  have d:=(CharP.cast_eq_zero_iff F 2 m).mp zero
  have t:=Nat.mod_eq_zero_of_dvd d
  change m%2=1 at odd
  omega
 have mp:m-1+1=m:=by change m%2=1 at odd;omega
 let H:=C (m:F)*g+ell*g.derivative
 have Hx:H.eval x≠0:=by
  simpa [H,ell,eval_add,eval_mul] using (mul_ne_zero mc gn)
 have Hn:H≠0:=fun z=> Hx (by simp[z])
 have h:p.derivative=ell^(m-1)*H:=by
  rw[e,derivative_mul,derivative_X_sub_C_pow]
  change C (m:F)*ell^(m-1)*g+ell^m*g.derivative=_
  conv_lhs=> arg 2;arg 1;rw[<-mp,pow_succ]
  unfold H
  ring
 have en:p.derivative≠0:=by
  rw[h]
  exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn
 refine ⟨en,?_⟩
 rw[h,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn),
  rootMultiplicity_eq_zero Hx]
 change ((Polynomial.X-C x)^(m-1)).rootMultiplicity x+0+1=m
 rw[rootMultiplicity_X_sub_C_pow,add_zero,mp]
private theorem uA93 {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i<=3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (i:I) (hk:D.k i=1):H.rootMultiplicity (ufu i)≠1:=by
 intro small
 have hmap_ne: ∀ p:K[X],p≠0->p.map ι≠0:=
  fun p hp=> (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hu:=u1L S mid R T normal (D.y i) (ufu i)
 dsimp only at hu
 have hM:(Ndom.map ι).rootMultiplicity (ufu i)=1:=uup i
 rw[hM,mul_one] at hu
 obtain ⟨hmod,hm_ge,h1,hform⟩:=hu
 have hnode:ufu i=ι (BinaryIRSProfile.domain i):=rfl
 have hC_dvd:(X-C (ufu i))^(2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι:=by
  have hrec:=u2U D mid i
  have heq:D.gj 2*C (D.y i)^4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i)^4):=by
   rw[<- map_pow];ring
  rw[heq] at hrec
  have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
  rw[hnode]
  simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
   Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
 have hCne:(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι≠0:=
  hmap_ne _ (uoi S mid (D.y i)).2.2.2.1
 have hCge:2*D.k i-1<=((D.gj 0+D.gj 2*C ((D.y i)^4)).map ι).rootMultiplicity (ufu i):=
  (Polynomial.le_rootMultiplicity_iff hCne).mpr hC_dvd
 have hb:=mul_ne_zero hn (ulM (ufV D 1))
 have hz:=mul_ne_zero z43_mn hb
 have q:(Ndom.map ι*(H*uhp (ufV D 1))).rootMultiplicity (ufu i)=3:=by
  rw[rootMultiplicity_mul hz,hM,rootMultiplicity_mul hb,uxS,hk,small]
  decide
 have j:=(uAtH _ (ufu i) hz (by rw[q])).2
 rw[q] at j
 change (z43J D H).rootMultiplicity (ufu i)+1=3 at j
 have g:=(uzj S mid eq).2 (ufu i)
 simp only[utL,hk,one_ne_zero,↓reduceIte,hM,mul_one,add_zero,z43W] at g
 omega
private theorem uCc6 {F:Type*} [Field F] [CharP F 2] {J D:F[X]} {x:F}
  (jn:J≠0) (dn:D≠0) (four:4∣J.rootMultiplicity x) (hz:hasseD 2 J D=0)
  (two:D.rootMultiplicity x=2):False:=by
 obtain ⟨U,hU⟩:=pow_rootMultiplicity_dvd J x
 have hu:U.eval x≠0:=by
  intro h
  apply (rootMultiplicity_le_iff jn x _).mp le_rfl
  rw[pow_succ]
  obtain ⟨v,hv⟩:=dvd_iff_isRoot.mpr (show IsRoot U x from h)
  exact ⟨v,hU.trans (by rw[hv,mul_assoc])⟩
 obtain ⟨d,hd⟩:=four
 let A:=(Polynomial.X-C x)^d
 have eq:J=A^(2^2)*U:=by
  unfold A
  rw[<-pow_mul,show d*2^2=J.rootMultiplicity x by omega]
  exact hU
 have an:A^(2^2)≠0:=by intro n;rw[eq,n,zero_mul] at jn;contradiction
 unfold hasseD at hz
 rw[eq,u2a _ _ 2 2 (by decide),ite_eq_right (by decide:(2:ℕ)≠2^2),add_zero,
  mul_left_comm D,mul_assoc (A^_),<-mul_add] at hz
 have z:hasseD 2 D U=0:=by
  unfold hasseD
  have e:=(mul_eq_zero.mp hz).resolve_left an
  linear_combination e
 have div:4∣D.rootMultiplicity x:=u7w x D U dn hu 1 (by omega) z
 omega
private theorem uA92 {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (hz:hasseD 2 (z43J D H) (H*uhp (ufV D 1)).derivative=0)
  (i:I) (hk:D.k i=1):H.rootMultiplicity (ufu i)≠2:=by
 intro h
 have pm:(Ndom.map ι).rootMultiplicity (ufu i)=1:=uup i
 have hb:=mul_ne_zero hn (ulM (ufV D 1))
 have ord:(H*uhp (ufV D 1)).rootMultiplicity (ufu i)=3:=by
  rw[rootMultiplicity_mul hb,h,uxS,hk]
  decide
 obtain ⟨dn,t⟩:=uAtH _ (ufu i) hb (by rw[ord])
 obtain ⟨jn,g⟩:=uzj S mid eq
 have u:=g (ufu i)
 have c:=(u1L S mid R T normal (D.y i) (ufu i)).1
 simp only[utL,hk,one_ne_zero,↓reduceIte,pm,mul_one,add_zero,z43W] at u c
 exact uCc6 (x:=ufu i) jn dn (by omega) hz (by omega)
theorem uAt3 {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i<=3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (k:ℕ) (ck:k<=3) (strong:k=3->hasseD 2 (z43J D H) (H*uhp (ufV D 1)).derivative=0)
  (off:ℕ) (d:(∑ i,H.rootMultiplicity (ufu i))+4*off<= H.natDegree):
  let exc:=(Finset.univ.filter fun i:I=> D.k i=2 /\
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).map ufu
  k*D.n1+(∑ x∈exc,H.rootMultiplicity x)+16*D.n3+4*off <=
   k*((ufV D 1).filter fun x=> H.rootMultiplicity x=0).card+H.natDegree:=by
 intro exc
 let clean:=(ufV D 1).filter fun x=> H.rootMultiplicity x=0
 let cost (i:I):=(if D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 then
   H.rootMultiplicity (ufu i) else 0)+(if 3<= D.k i then 16 else 0)
 have pt: ∀ i∈(Finset.univ:Finset I),
   k*(if D.k i=1 then 1 else 0)+cost i <=
   k*(if ufu i∈clean then 1 else 0)+H.rootMultiplicity (ufu i):=by
  intro i _
  have hl:=(uACm S mid cap R T normal i).1
  have hh:=uACl D hn eq i
  by_cases hk:D.k i=1
  ·have nb:cost i=0:=by simp[cost,hk]
   have no:=uA93 S mid cap R T normal hn eq i hk
   have no2 (h3:k=3):=uA92 S mid R T normal hn eq (strong h3) i hk
   simp only[clean,Finset.mem_filter,utL,hk,true_and,nb,↓reduceIte]
   split_ifs<;>simp only[mul_one,mul_zero]<;>omega
  ·rw[ite_eq_right hk,mul_zero]
   unfold cost u1M at *
   split_ifs at hl ⊢<;>omega
 have hb: ∑ i,cost i=(∑ x∈exc,H.rootMultiplicity x)+16*D.n3:=by
  unfold cost exc ubN.n3
  rw[Finset.sum_add_distrib,Finset.sum_map,<- Finset.sum_filter,<- Finset.sum_filter,
   Finset.sum_const,smul_eq_mul]
  ring
 have h:=Finset.sum_le_sum pt
 rw[Finset.sum_add_distrib,hb,Finset.sum_add_distrib,<- Finset.mul_sum,<- Finset.mul_sum] at h
 have hc: ∑ i,(if ufu i∈clean then (1:ℕ) else 0)<= clean.card:=by
  have f: ∑ x∈Finset.univ.map ufu,(if x∈clean then (1:ℕ) else 0)<= clean.card:=by
   rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
   exact Finset.card_le_card fun _ h=> (Finset.mem_filter.mp h).2
  simpa only [Finset.sum_map] using f
 have c1: ∑ i,(if D.k i=1 then (1:ℕ) else 0)=D.n1:=by
  unfold ubN.n1
  rw[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
 change k*D.n1+(∑ x∈exc,H.rootMultiplicity x)+16*D.n3+4*off<=k*clean.card+_
 rw[c1] at h
 have cut:=Nat.mul_le_mul_left k hc
 omega
end
section
theorem uAXS:Ndom.map ι =
  linear (ι.comp (algebraMap BF64 K)) low6+(linear (ι.comp (algebraMap BF64 K)) high6)^(2^8):=by
 have map (xs:List BF64):(linear (algebraMap BF64 K) xs).map ι =
    linear (ι.comp (algebraMap BF64 K)) xs:=by
  have e:(mapRingHom ι).comp (C.comp (algebraMap BF64 K)) =
    C.comp (ι.comp (algebraMap BF64 K)):=by ext;simp
  unfold linear
  have h:=leval_map (C.comp (algebraMap BF64 K)) (mapRingHom ι) xs (Polynomial.X:K[X])
  rw[e] at h
  simpa using h
 rw[split6,Polynomial.map_add,Polynomial.map_pow,map,map]
end
end ProximityPrize.SubmissionBinaryLower.ujy
end
end UnitZGlobal60
end
