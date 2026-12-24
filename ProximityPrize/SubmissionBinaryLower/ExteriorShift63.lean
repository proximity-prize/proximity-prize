import ProximityPrize.SubmissionBinaryLower.ExteriorWindowCuts63
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Shift63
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

private def loc (w : Fin 3 → Fin 8 → F[X]) (e p h l : F[X]) : F[X][X] :=
 ∑ i, ∑ j, step (w i j) * (C e*here h + C p)^i.val * C e^(2-i.val) * here l^j.val

private theorem loc_deg {w : Fin 3 → Fin 8 → F[X]} {e : F[X]} {k d : ℕ}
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
 (w : Fin 3 → Fin 8 → F[X]) (e p h l : F[X]) :
 see σ y x (loc w e p h l) =
 ∑ i,∑ j,(w i j).eval₂ σ (x+y)*(e.eval₂ σ x*h.eval₂ σ y + p.eval₂ σ x)^i.val *
  (e.eval₂ σ x)^(2-i.val) * (l.eval₂ σ y)^j.val := by
 simp only [loc,map_sum,map_mul,map_add,map_pow,see_here,see_step,see_eval,add_comm]

private theorem loc_zero {w : Fin 3 → Fin 8 → F[X]} (f : Frame S 256 8192 h l p)
 (rel : (∑ i,∑ j,w i j * h^i.val * S.U^j.val * (S.e^256)^(7-j.val)) = 0)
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
 apply (hu.pow 1792).mul_right_inj.mp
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
 have rj := show j.val+(7-j.val)=7 by omega
 generalize (S.e.eval₂ σ a) = v
 have i2 : v^i.val * v^(2-i.val)=v^2 := by rw [←pow_add,ri]
 have j2 : (v^(2^8))^j.val * (v^(2^8))^(7-j.val)=v^1792 := by rw [←pow_add,rj,←pow_mul];rfl
 linear_combination (w i j).eval₂ σ (a+y)*(h.eval₂ σ (a+y))^i.val*(l.eval₂ σ y)^j.val *
   (v^1792*i2-v^2*j2)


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



private def poly (w:Fin 8 → F[X]):F[X][X]:=∑ j,C (w j)*X^j.val

private theorem degree_poly (w:Fin 8 → F[X]):(poly w).natDegree<8:=by
  apply Nat.lt_succ_iff.mpr
  unfold poly
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (by rw[natDegree_X_pow];omega)

private def move (l:F[X]) (w:Fin 8 → F[X]) (j:Fin 8):F[X]:=
  (taylor l (poly w)).coeff j.val

private theorem zero_move (l:F[X]) (w:Fin 8 → F[X]) (h:∀ j,move l w j=0):
    ∀ j,w j=0:=by
  have z:taylor l (poly w)=0:=by
    apply Polynomial.ext
    intro n
    rw[coeff_zero]
    by_cases small:n<8
    · exact h ⟨n,small⟩
    exact coeff_eq_zero_of_natDegree_lt (by rw[natDegree_taylor];have:=degree_poly w;omega)
  have a:poly w=0:=by
    have e:=congrArg (taylor l) z
    rw[taylor_taylor,CharTwo.add_self_eq_zero,taylor_zero] at e
    simpa using e
  intro j
  have e:=congrArg (fun p:F[X][X]=>p.coeff j.val) a
  dsimp only [poly] at e
  rw[finsetSum_coeff,Finset.sum_eq_single j] at e
  · simpa using e
  · intro i _ ij
    have ne:i.val≠j.val:=fun h=>ij (Fin.ext h)
    simp[coeff_C_mul_X_pow,ne,Ne.symm ne]
  · simp

private def component (A l:F[X]) (w:Fin 8 → F[X]):F[X][X]:=
  ∑ j,C (A*l^j.val)*here (w j)

private theorem translate (l A:F[X]) (w:Fin 8 → F[X]):
    C A*(∑ j,here (w j)*(C l+here l)^j.val)=component A l (move l w):=by
  let ρ:F[X] →+* F[X][X]:=mapRingHom C
  let σ:F[X][X] →+* F[X][X]:=eval₂RingHom ρ (C l)
  have xx:taylorAlgHom l (X:F[X][X])=X+C l:=by
    change taylor l X=_
    exact taylor_X _
  have sc (v:F[X]):σ (C v)=here v:=by
    change (C v).eval₂ ρ (C l)=_
    rw[eval₂_C];rfl
  have sx:σ X=C l:=by
    change X.eval₂ ρ (C l)=_
    rw[eval₂_X]
  have tc (v:F[X]):taylorAlgHom l (C v)=C v:=taylor_C _ _
  have tr:σ (taylor l (poly w))=∑ j,here (w j)*(C l+here l)^j.val:=by
    change σ (taylorAlgHom l (poly w))=_
    simp only [poly,map_sum,map_mul,map_pow,map_add,tc,xx,sc,sx]
  rw[←tr]
  change C A*((taylor l (poly w)).eval₂ ρ (C l))=_
  have lt:(taylor l (poly w)).natDegree<8:=by rw[natDegree_taylor];exact degree_poly _
  rw[(taylor l (poly w)).eval₂_eq_sum_range' ρ lt (C l),←Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw[map_mul,map_pow]
  change C A*(here (move l w i)*(C l)^i.val)=_
  ring

private theorem project_sum (t:ℕ) (u:Fin 8 → F[X][X]) (s:Finset (Fin 8)):
    project t (∑ i∈s,u i)=∑ i∈s,project t (u i):=by
  induction s using Finset.induction_on with
  | empty => ext n;simp[project_coeff]
  | insert i s ni ih => rw[Finset.sum_insert ni,project_add,ih,Finset.sum_insert ni]

def eight (l:F[X]) (w:Fin 8 → F[X]):F[X]:=∑ j,l^j.val*(w j)^256

def Independent (e r l:F[X]):Prop:=
  ∀ a b c:Fin 8 → F[X],
    e^2*eight l a + (r*e)*eight l b + r^2*eight l c = 0 →
    (∀ j,a j=0) ∧ (∀ j,b j=0) ∧ (∀ j,c j=0)

private theorem project_component (t:ℕ) (A l:F[X]) (w v:Fin 8 → F[X])
    (h:∀ j,residue 256 t (w j)=X^t*(v j)^256):
    (project t (component A l w)).eval X=X^t*(A*eight l v):=by
  unfold component eight
  rw[project_sum,eval_finsetSum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw[project_base,h]
  ring

private theorem kill [PerfectRing F 2] {e r l:F[X]} (ind:Independent e r l)
    (a b c:Fin 8 → F[X])
    (van:(X+C X)^256 ∣ component (e^2) l a+component (r*e) l b+component (r^2) l c):
    (∀ j,a j=0) ∧ (∀ j,b j=0) ∧ (∀ j,c j=0):=by
  have pass (t:ℕ):
      (∀ j,residue 256 t (a j)=0) ∧ (∀ j,residue 256 t (b j)=0) ∧
      (∀ j,residue 256 t (c j)=0):=by
    choose a' ha using (fun j=>rootAux256 t (a j))
    choose b' hb using (fun j=>rootAux256 t (b j))
    choose c' hc using (fun j=>rootAux256 t (c j))
    have z:=project_zero t van
    rw[project_add,project_add,eval_add,eval_add,project_component _ _ _ _ _ ha,
      project_component _ _ _ _ _ hb,project_component _ _ _ _ _ hc,←mul_add,←mul_add] at z
    obtain ⟨az,bz,cz⟩:=ind a' b' c' ((mul_eq_zero.mp z).resolve_left (pow_ne_zero _ X_ne_zero))
    simp [ha,hb,hc,az,bz,cz]
  have eq (v:F[X]) (z:∀ t,residue 256 t v=0):v=0:=by
    ext n
    simpa using congrArg (fun p:F[X]=>p.coeff n) (z (n%256))
  exact ⟨fun j=>eq _ (fun t=>(pass t).1 j),fun j=>eq _ (fun t=>(pass t).2.1 j),
    fun j=>eq _ (fun t=>(pass t).2.2 j)⟩

private theorem ident {e:F[X]} (w:Fin 3 → Fin 8 → F[X]) (hh:AddPoly h) (ll:AddPoly l):
    taylorAlgHom X (loc w e p h l)=
      component (e^2) l (move l (fun j=>w 0 j+w 1 j*h+w 2 j*h^2))+
      component ((e*h+p)*e) l (move l (w 1))+
      component ((e*h+p)^2) l (move l (w 2)):=by
  have ct (v:F[X]):taylorAlgHom X (C v)=C v:=taylor_C _ _
  rw[←translate,←translate,←translate]
  simp only [loc,map_sum,map_mul,map_add,map_pow,ct,undo,spread _ hh,spread _ ll,
    Fin.sum_univ_three,Fin.val_zero,Fin.val_one,Fin.val_two,Nat.sub_zero,
    show (2:ℕ)-1=1 by decide,Nat.sub_self,pow_zero,pow_one,mul_one]
  rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_add_distrib,←Finset.sum_add_distrib,
    ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [here,map_add,map_mul,map_pow,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    add_pow_char _ _ 2]
  ring_nf
  simp only [CharTwo.two_eq_zero,mul_zero,add_zero,zero_add]
private theorem clearGrid [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
 (rt : Joint S R) {c:ℕ} (big : 46*c+2*c < R.card) (de : S.e.natDegree ≤ c) (dp : p.natDegree ≤ c)
 (ind : Independent S.e (S.e*h+p) l)
 (w : Fin 3 → Fin 8 → F[X]) (dw : ∀ i j,(w i j).natDegree≤46*c)
 (van : (∑ i,∑ j,w i j * h^i.val * S.U^j.val * (S.e^256)^(7-j.val)) = 0) :
 ∀ i j,w i j = 0 := by
 have dv := allShift (loc w S.e p h l) ((loc_deg dw de dp).trans_lt big)
  (fun x hx => loc_zero f van x (rt _ hx))
 rw [ident w f.high f.low] at dv
 obtain ⟨a,b,d⟩:=kill ind _ _ _ dv
 have az:=zero_move _ _ a
 have bz:=zero_move _ _ b
 have dz:=zero_move _ _ d
 intro s t
 fin_cases s
 · simpa [bz,dz] using az t
 · exact bz t
 · exact dz t

theorem price [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
 (rt : Joint S R) (dh : h.natDegree = 8192) (lo : 3840 ≤ S.U.natDegree)
 (hi : S.U.natDegree ≤ 17920) (ind : Independent S.e (S.e*h+p) l) :
 3 * R.card ≤ 2090 + S.U.natDegree := by
 by_contra! big
 have top:=f.top
 let c:=max S.e.natDegree p.natDegree
 have de:S.e.natDegree≤c:=le_max_left _ _
 have dp:p.natDegree≤c:=le_max_right _ _
 have dc:256*c≤S.U.natDegree:=by unfold c;omega
 have ax:=f.hiAxis61 dh (by decide) c (le_refl _)
 obtain ⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z : Fin 3 × Fin 8 × Fin (46*c+1)) : F[X] :=
   h ^ z.1.val * S.U ^ z.2.1.val * (S.e^256)^(7-z.2.1.val) * X^z.2.2.val
 have pk (z) : Packed S 2 (7*S.ℓ) (2*c+46*c) (B z) := by
  have p1 : Packed S 2 0 (2*c) (h^z.1.val) := by
   have q := (ax.1.pow (2-z.1.val)).mul (ax.2.pow z.1.val)
   have hz : z.1.val ≤ 2 := by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    ← add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have p2 : Packed S 0 (7*S.ℓ) 0 (S.U ^ z.2.1.val * (S.e^256)^(7-z.2.1.val)) := by
   have q := (pu.pow z.2.1.val).mul (pv.pow (7-z.2.1.val))
   rw [mul_zero,mul_zero,zero_add,←add_mul,show z.2.1.val+(7-z.2.1.val)=7 by omega,
     f.len] at q
   rw [f.len]
   exact q
  simpa only [B,add_zero,zero_add,←mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
    (c' := 2*c+46*c) (by omega)
 have deg (z) : (B z).natDegree ≤ 16384+7*S.U.natDegree+46*c := by
  have d1 : (h^z.1.val).natDegree ≤ 16384 := by rw [natDegree_pow,dh]; omega
  have d2 : (S.U^z.2.1.val * (S.e^256)^(7-z.2.1.val)).natDegree ≤ 7*S.U.natDegree := by
   apply natDegree_mul_le.trans
   rw [natDegree_pow,natDegree_pow,natDegree_pow]
   apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree ≤ S.U.natDegree by omega)) _).trans
   rw [←add_mul,show z.2.1.val+(7-z.2.1.val)=7 by omega]
  unfold B
  rw [mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow];omega))
 have good (w : Fin 3 × Fin 8 × Fin (46*c+1) → F) (nz : w≠0) :
  (∑ z,C (w z)*B z)≠0 := by
  intro hz
  let r (i : Fin 3) (j : Fin 8) : F[X] := row (fun t : Fin (46*c+1) => w (i,j,t))
  have van : (∑ i,∑ j,r i j * h^i.val * S.U^j.val * (S.e^256)^(7-j.val)) = 0 := by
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
  exact row_zero (fun t : Fin (46*c+1) => w (i,j,t)) (zr i j) t
 have cnt : (2*c+46*c+1)*23 < Fintype.card (Fin 3 × Fin 8 × Fin (46*c+1)) := by
   simp only [Fintype.card_prod,Fintype.card_fin]
   omega
 obtain ⟨Q,qn,qd,cut⟩ := interpolateWith S B 2 (7*S.ℓ) (2*c+46*c) 23 _ pk deg good
    (by rw [f.len]; decide) cnt
 have bound : Cut S ((16384+7*S.U.natDegree+46*c)/23) := ⟨23,by decide,Q,qn,by omega,cut⟩
 have cc := cut_card bound rt
 omega






theorem dependent [IsAlgClosed F] {B J D:F[X]} {R:Finset F} {m ex v off ht:ℕ}
    (w:JetWindow63 B J D R m ex v off ht):
    ∃ (η:BF64 →+* F) (S:Source F) (p:F[X]), Split60 S η p ∧ Joint S R ∧
     3840≤S.U.natDegree ∧ S.U.natDegree≤17920 ∧
     2090+S.U.natDegree+m<4*R.card ∧
     ¬Independent S.e (S.e*linear η high6+p) (linear η low6):=by
  obtain ⟨_,_,sub,η,S,p,g,f,_,_,_,dy,_,joint,_,miss,high,u,_,lb,ub,ep⟩:=w
  have hu:3840≤S.U.natDegree:=by
    by_contra! small
    have low:=Exterior63.low_price63 η f joint (by omega) small ep
    omega
  have hd:S.U.natDegree≤17920:=by
    by_contra! big
    have high:=Exterior63.high_price63 η f joint big ub
    omega
  refine ⟨η,S,p,f,joint,hu,hd,miss,?_⟩
  intro ind
  have dh:(linear η high6).natDegree=8192:=linear_degree η high6 13 (by decide) (by decide +kernel)
  have pay:=price f joint dh hu hd ind
  omega
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Shift63
