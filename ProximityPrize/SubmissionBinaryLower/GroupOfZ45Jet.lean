import ProximityPrize.SubmissionBinaryLower.GroupOfZ45Trace

-- Source unit Z45Cover.lean
section UnitOfZ45Cover
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] [CharP F 2]
variable {S : Source F} {η : BF64 →+* F} {p : F[X]}
variable {a b c Zp W : F[X]}
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)

theorem low_roots [IsAlgClosed F] (f : Split S η p) (t : Link S a b c Zp W) :
    ∃ (z : F) (w : F[X]), z≠0 ∧ w.natDegree=1 ∧
      ∀ x : F, S.e.IsRoot x →
        (linear η low5*C z+w^(2^7)).IsRoot x ∧ S.e.rootMultiplicity x≤1 ∧
          W.rootMultiplicity x=a.rootMultiplicity x+1 := by
  obtain ⟨az,ab,_,aw⟩ := form f t
  obtain ⟨g,d,w,gn,dn,cop,ea,er⟩ := ab
  let B:=linear η low5*d^(2^7)+w^(2^7)
  have eb : b=g*B := by
    unfold B
    rw [show (2:ℕ)^7=128 by decide]
    linear_combination er - linear η low5*ea - (g*d^128*linear η low5)*CharTwo.two_eq_zero (R:=F[X])
  obtain ⟨bn,bd,small⟩ := power_sum η d w dn cop
  have cheap (x : F) (hx : B.IsRoot x) : d.rootMultiplicity x=0 := by
    apply rootMultiplicity_eq_zero
    intro he
    have wn : w.eval x≠0 := by
      obtain ⟨r,s,e⟩ := cop
      intro z
      have h := congrArg (eval x) e
      change d.eval x=0 at he
      simp [eval_mul,eval_add,he,z] at h
    change d.eval x=0 at he
    change B.eval x=0 at hx
    unfold B at hx
    rw [eval_add,eval_mul,eval_pow,eval_pow,he,zero_pow (by decide : (2:ℕ)^7≠0),
         mul_zero,zero_add] at hx
    exact pow_ne_zero _ wn hx
  obtain ⟨lo,hi,_,_⟩ := sizes f t
  change B.natDegree=max (64+128*d.natDegree) (128*w.natDegree) at bd
  obtain ⟨l,h,hb⟩ := trace_sum S.e B c lo hi t.dc (by omega)
    (trace_bound f t az aw B d g gn dn bn ea eb small cheap)
  have ed : d.natDegree=0 := by omega
  have wd : w.natDegree=1 := by omega
  obtain ⟨u,hu⟩ := natDegree_eq_zero.mp ed
  have un : u≠0 := by intro n;apply dn;rw [←hu,n,map_zero]
  refine ⟨u^(2^7),w,pow_ne_zero _ un,wd,?_⟩
  intro x hx
  have ex := (rootMultiplicity_pos f.en).mpr hx
  have le := hb x
  have sm : B.rootMultiplicity x≤1 := small x
  have hB := (rootMultiplicity_pos bn).mp (show 0< B.rootMultiplicity x by omega)
  rw [map_pow,hu]
  refine ⟨hB,by omega,?_⟩
  rw [on_e f t x hx,ea,eb,rootMultiplicity_mul (mul_ne_zero gn bn),
    rootMultiplicity_mul (mul_ne_zero gn (pow_ne_zero _ dn)),mult_pow _ dn,cheap x hB]
  have one : B.rootMultiplicity x=1 := by omega
  rw [one,mul_zero,add_zero]

theorem high_roots [IsAlgClosed F] (f : Split S η p) (t : Link S a b c Zp W) :
    ∃ (d w : F[X]), d≠0 ∧ d.natDegree≤10 ∧ w.natDegree≤10 ∧
      ∀ x : F, S.e.IsRoot x → W.rootMultiplicity x=a.rootMultiplicity x+1 →
        (d*linear η right5+w).IsRoot x := by
  obtain ⟨_,_,av,_⟩ := form f t
  obtain ⟨g,d,w,gn,dn,_,ea,ev⟩ := av
  obtain ⟨lo,hi,pd,_⟩ := sizes f t
  have dd : d.natDegree≤10 := by
    have eq := congrArg natDegree ea
    rw [natDegree_mul t.an f.en,natDegree_mul gn (pow_ne_zero _ dn),natDegree_pow] at eq
    have da := t.da
    omega
  have wd : w.natDegree≤10 := by
    by_cases wn : w=0
    · rw [wn,natDegree_zero];decide
    have low : (linear η left5).natDegree≤64 := linear_degree_le η left5 6 (by decide)
    have small : (a*S.e).natDegree ≤ 1037 :=
      natDegree_mul_le.trans (Nat.add_le_add t.da hi)
    have vd : (g*w^128).natDegree ≤ 1280 := by
      rw [←ev]
      exact (natDegree_add_le _ _).trans (max_le
        ((natDegree_add_le _ _).trans (max_le
          (natDegree_mul_le.trans ((Nat.add_le_add small low).trans (by decide)))
          (natDegree_mul_le.trans ((Nat.add_le_add t.da pd).trans (by decide)))))
        (natDegree_mul_le.trans ((Nat.add_le_add t.dc hi).trans (by decide))))
    rw [natDegree_mul gn (pow_ne_zero _ wn),natDegree_pow] at vd
    omega
  refine ⟨d,w,dn,dd,wd,?_⟩
  intro x hx ord
  let R := d*linear η right5+w
  have eq : g*R^(2^7)=W*S.e^(2^7) := by
    unfold R
    rw [add_pow_char_pow _ _ 2,mul_pow,t.bw,f.ej,upper5]
    rw [show (128:ℕ)=2^7 by decide] at ea ev
    linear_combination -ev - (linear η right5)^(2^7)*ea
  have nr : R≠0 := by
    intro n
    apply mul_ne_zero t.wn (pow_ne_zero (2^7) f.en)
    rw [←eq,n,zero_pow (by decide : (2:ℕ)^7≠0),mul_zero]
  have atx := congrArg (rootMultiplicity x) eq
  have ea' := congrArg (rootMultiplicity x) ea
  rw [rootMultiplicity_mul (mul_ne_zero gn (pow_ne_zero _ nr)),
    rootMultiplicity_mul (mul_ne_zero t.wn (pow_ne_zero _ f.en)),mult_pow _ nr,mult_pow _ f.en] at atx
  rw [rootMultiplicity_mul (mul_ne_zero t.an f.en),
    rootMultiplicity_mul (mul_ne_zero gn (pow_ne_zero _ dn))] at ea'
  norm_num at atx
  have xp := (rootMultiplicity_pos f.en).mpr hx
  exact (rootMultiplicity_pos nr).mp (by omega)

end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end UnitOfZ45Cover

-- Source unit Z45Scale.lean
section UnitOfZ45Scale
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] [CharP F 2]

variable {S : Source F} {η : BF64 →+* F} {p : F[X]}

omit [CharP F 2] in
theorem scale_eq (f : Split S η p) (e0 : S.e.natDegree=0)
    (u v : F[X]) (eq : u*(S.J*S.e^127)=v*S.U) :
    ∃ q : F[X], q.natDegree ≤ p.natDegree ∧
      u*(linear η high5 + q) = v*(linear η low5 + q^(2^7)) := by
  obtain ⟨z,hz⟩ := natDegree_eq_zero.mp e0
  have zn : z≠0 := by intro hc;apply f.en;rw [←hz,hc,map_zero]
  let q := C z⁻¹*p
  have id : C z*q=p := by
    unfold q
    rw [←mul_assoc,←map_mul,mul_inv_cancel₀ zn,map_one,one_mul]
  have aa : C z*(linear η high5+q)=S.J := by rw [mul_add,id,hz,mul_comm,f.ej]
  have bb : (C z)^(2^7)*(linear η low5+q^(2^7))=S.U := by
    rw [mul_add,←mul_pow,id,hz,mul_comm,f.eu,f.len,show (128:ℕ)=2^7 by decide]
  refine ⟨q,natDegree_C_mul_le _ _,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero (2^7) (C_ne_zero.mpr zn))
  rw [←aa,←bb,←hz] at eq
  rw [show (2:ℕ)^7=127+1 by decide,pow_succ] at eq ⊢
  linear_combination eq

theorem scalar_eq (η : BF64 →+* F) (q : F[X]) (qd : q.natDegree≤160)
    (u v : F[X]) (un : u≠0) (vn : v≠0)
    (eq : u*(linear η high5 + q) = v*(linear η low5 + q^(2^7))) (cop : IsCoprime u v)
    (pur : ∀ i, 0 < i → i < 128 → hasseDeriv i u=0 ∧ hasseDeriv i v=0) : False := by
  let L := linear η low5
  let H := linear η high5
  have ld := hasseDeriv_linearized_natDegree_le_zero _ (linear_shape η low5) 64 (by decide)
  have hd := hasseDeriv_linearized_natDegree_le_zero _ (linear_shape η high5) 64 (by decide)
  have ln : hasseDeriv 64 L ≠ 0 := by
    intro hn
    have t := congrArg (fun r : F[X] => r.coeff 0) hn
    rw [hasseDeriv_coeff,coeff_zero,zero_add,Nat.choose_self,Nat.cast_one,one_mul] at t
    have nz : atIndex low5 6≠0 := by decide +kernel
    exact (map_ne_zero η).mpr nz ((coeff_linear η low5 6).symm.trans t)
  have d := congrArg (hasseDeriv 64) eq
  rw [tail_split _ _ _ (by decide) (fun i ip lt => (pur _ ip (by omega)).1),
      tail_split _ _ _ (by decide) (fun i ip lt => (pur _ ip (by omega)).2),
      (pur 64 (by decide) (by decide)).1,(pur 64 (by decide) (by decide)).2,
      zero_mul,zero_mul,add_zero,add_zero,map_add,map_add,
      hasseDeriv_pow_two_pow_of_not_dvd 7 64 (by decide),add_zero] at d
  have ud : u.natDegree=0 := by
    have dv : u ∣ hasseDeriv 64 L := cop.dvd_of_dvd_mul_left ⟨_,d.symm⟩
    exact Nat.eq_zero_of_le_zero ((natDegree_le_of_dvd dv ln).trans ld)
  have vd : v.natDegree≤96 := by
    have t := congrArg natDegree d
    rw [natDegree_mul vn ln] at t
    have b := Polynomial.natDegree_hasseDeriv_le q 64
    have a := (natDegree_mul_le (p:=u) (q:=hasseDeriv 64 H+hasseDeriv 64 q)).trans
      (Nat.add_le_add_left (natDegree_add_le _ _) _)
    unfold H at a
    omega
  have vz : v.natDegree=0 := by
    by_contra hn
    have dv := (pur v.natDegree (by omega) (by omega)).2
    rw [hasseDeriv_natDegree_eq_C] at dv
    exact (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr vn)) dv
  obtain ⟨a,ha⟩ := natDegree_eq_zero.mp ud
  obtain ⟨b,hb⟩ := natDegree_eq_zero.mp vz
  have an : a≠0 := fun z => un (by rw [←ha,z,map_zero])
  apply no_scalar η q (by omega) (a⁻¹*b)
  rw [map_mul,hb,mul_assoc,←eq,←ha,←mul_assoc,←map_mul,inv_mul_cancel₀ an,map_one,one_mul]

theorem independent [IsAlgClosed F] (f : Split S η p) (u v : F[X]) (un : u≠0) (vn : v≠0)
    (eq : u*(S.J*S.e^127)=v*S.U) (cop : IsCoprime u v)
    (du : u.natDegree≤2000) (dv : v.natDegree≤2000) : False := by
  obtain ⟨ed,pd,pur⟩ := ratio_low f u v un vn eq cop du dv
  obtain ⟨q,qd,hq⟩ := scale_eq f ed u v eq
  exact scalar_eq η q (qd.trans pd) u v un vn hq cop pur

end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end UnitOfZ45Scale

-- Source unit Z45Break.lean
section UnitOfZ45Break
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] [CharP F 2]
variable {S : Source F} {η : BF64 →+* F} {p : F[X]}
variable {a b c Zp W : F[X]}
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)

theorem no_link [IsAlgClosed F] (f : Split S η p) (t : Link S a b c Zp W) : False := by
  obtain ⟨z,w,zn,wd,hlo⟩ := low_roots f t
  obtain ⟨d,r,dn,dd,rd,hhi⟩ := high_roots f t
  obtain ⟨lo,_,_,_⟩ := sizes f t
  let k := (w.coeff 1)^(2^7)
  let B:= linear η low5*C z+w^(2^7)
  let T:= B-C k*linear η right5
  let U:= T*d-C k*r
  obtain ⟨tl,th⟩ : 32≤ T.natDegree ∧ T.natDegree≤64 := skewer η z zn w wd
  have tn : T≠0 := by intro n;rw [n,natDegree_zero] at tl;omega
  have ud : U.natDegree=T.natDegree+d.natDegree := by
    have low := (natDegree_C_mul_le k r).trans rd
    unfold U
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_mul tn dn];omega),
      natDegree_mul tn dn]
  have un : U≠0 := by intro n;rw [n,natDegree_zero] at ud;omega
  let R:= S.e.roots.toFinset
  have pt (x : F) (_ : x∈R) : S.e.rootMultiplicity x≤ U.rootMultiplicity x := by
    by_cases ex : S.e.IsRoot x
    · obtain ⟨hb,sm,ord⟩ := hlo x ex
      have hh := hhi x ex ord
      have hu : U.IsRoot x := by
        change B.eval x=0 at hb
        change eval x (d*linear η right5+r)=0 at hh
        rw [eval_add,eval_mul] at hh
        unfold U T
        rw [IsRoot,eval_sub,eval_mul,eval_mul,eval_sub,eval_mul,hb]
        linear_combination -(eval x (C k))*hh
      exact sm.trans ((rootMultiplicity_pos un).mpr hu)
    rw [rootMultiplicity_eq_zero ex];omega
  have es := sum_multiplicities_eq_degree S.e R (by exact Finset.Subset.refl _)
  have cut := (Finset.sum_le_sum pt).trans (sum_multiplicities_le_degree U R)
  omega

end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end UnitOfZ45Break

-- Source unit Z45Four.lean
section UnitOfZ45Four
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] [CharP F 2]
variable {S : Source F} {η : BF64 →+* F} {p : F[X]}
variable {a b c Zp W : F[X]}
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)

theorem three_terms [IsAlgClosed F] (f : Split S η p) (ad : a.natDegree≤900)
    (bd : b.natDegree≤900) (cd : c.natDegree≤900)
    (large : 15104≤ S.U.natDegree)
    (eq : a*S.J*S.U+b*S.J*S.e^(2^7)+c*S.e*S.U=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  by_cases az : a=0
  · rw [az,zero_mul,zero_mul,zero_add] at eq
    by_cases bz : b=0
    · rw [bz,zero_mul,zero_mul,zero_add] at eq
      exact ⟨az,bz,(mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right f.un)).resolve_right f.en⟩
    exfalso
    have cn : c≠0 := by
      intro z
      rw [z,zero_mul,zero_mul,add_zero] at eq
      exact mul_ne_zero (mul_ne_zero bz f.jn) (pow_ne_zero _ f.en) eq
    obtain ⟨g,u,v,gn,un,cop,eb,ec⟩ := reduce_pair b (-c) bz
    have vn : v≠0 := fun n => neg_ne_zero.mpr cn (by rw [ec,n,mul_zero])
    have eid : b*(S.J*S.e^127) = (-c)*S.U := by
      apply mul_right_cancel₀ f.en
      rw [show (2:ℕ)^7=127+1 by decide,pow_succ] at eq
      linear_combination eq
    rw [eb,ec,mul_assoc,mul_assoc] at eid
    rw [eb,natDegree_mul gn un] at bd
    have de := congrArg natDegree ec
    rw [natDegree_neg,natDegree_mul gn vn] at de
    exact independent f u v un vn (mul_left_cancel₀ gn eid) cop (by omega) (by omega)
  exfalso
  have bn : b≠0 := by
    intro n
    rw [n,zero_mul,zero_mul,add_zero,←add_mul] at eq
    have e := (mul_eq_zero.mp eq).resolve_right f.un
    have hi := congrArg natDegree (eq_neg_of_add_eq_zero_left e)
    rw [natDegree_mul az f.jn,f.jd,natDegree_neg] at hi
    have lo := natDegree_mul_le (p:=c) (q:=S.e)
    omega
  have cn : c≠0 := by
    intro n
    rw [n,zero_mul,zero_mul,add_zero] at eq
    have cp := f.redU
    rw [f.len,show (128:ℕ)=2^7 by decide] at cp
    have z : a*S.U+b*S.e^(2^7)=0 := by
      apply mul_right_cancel₀ f.jn
      linear_combination eq
    have dv : S.U ∣ b := cp.dvd_of_dvd_mul_right ⟨-a,by linear_combination z⟩
    have hi := natDegree_le_of_dvd dv bn
    omega
  obtain ⟨Zp,W,t⟩ := build_link f az bn cn ad bd cd large eq
  exact no_link f t

def Joint (S : Source F) (R : Finset F) : Prop :=
  ∀ x∈R, S.J.eval x=0 ∧ S.U.eval x=0 ∧ S.e.eval x≠0

omit [CharP F 2] in
theorem vanish_on (r : F[X]) (R : Finset F)
    (small : r.natDegree < R.card) (z : ∀ x∈R, r.eval x=0) : r=0 := by
  by_contra rn
  have sub : R ⊆ r.roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots rn).mpr (z x hx))
  have cut := (Finset.card_le_card sub).trans
    ((Multiset.toFinset_card_le _).trans (card_roots' r))
  omega

theorem four_terms [IsAlgClosed F] (f : Split S η p) {R : Finset F} (rt : Joint S R)
    (m : 900< R.card) (large : 15104≤ S.U.natDegree)
    (d : F[X]) (ad : a.natDegree≤900) (bd : b.natDegree≤900)
    (cd : c.natDegree≤900) (dd : d.natDegree≤900)
    (eq : a*S.J*S.U+b*S.J*S.e^(2^7)+c*S.e*S.U+d*S.e*S.e^(2^7)=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  have dz : d=0 := by
    apply vanish_on d R (dd.trans_lt m)
    intro x hx
    obtain ⟨j,u,e⟩ := rt x hx
    have t := congrArg (eval x) eq
    simp only [eval_add,eval_mul,eval_pow,j,u,mul_zero,zero_mul,zero_add,eval_zero] at t
    exact (mul_eq_zero.mp ((mul_eq_zero.mp t).resolve_right (pow_ne_zero _ e))).resolve_right e
  rw [dz,zero_mul,zero_mul,add_zero] at eq
  obtain ⟨ha,hb,hc⟩ := three_terms f ad bd cd large eq
  exact ⟨ha,hb,hc,dz⟩

end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end UnitOfZ45Four

-- Source unit Z45Square.lean
section UnitOfZ45Square
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] [CharP F 2]
variable {S : Source F} {η : BF64 →+* F} {p : F[X]}
variable {a b c Zp W : F[X]}
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)

theorem full_square [IsAlgClosed F] (f : Split S η p) {R : Finset F} (rt : Joint S R)
    (k : ℕ) (hk : k≤900) (m : 900< R.card) (large : 15104≤ S.U.natDegree)
    (w : Bool × Bool × Fin (k+1) → F) (hn : w≠0) :
    (∑ i, C (w i)*square S.J S.e S.U (S.e^S.ℓ) k i)≠0 := by
  let r (i j : Bool) := row (fun t => w (i,j,t))
  let v (i : Bool) := ∑ j, pick S.U (S.e^S.ℓ) j * r i j
  have eq : (∑ i, C (w i)*square S.J S.e S.U (S.e^S.ℓ) k i) =
      ∑ i, pick S.J S.e i * v i := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    unfold v
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold r row
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    unfold square
    ring
  rw [eq]
  intro z
  simp only [v,Fintype.sum_bool,pick,ite_true,Bool.false_eq_true,ite_false] at z
  rw [f.len,show (128:ℕ)=2^7 by decide] at z
  have rd (i j) : (r i j).natDegree≤900 := (row_deg _).trans hk
  have id : r true true*S.J*S.U+r true false*S.J*S.e^(2^7)+
      r false true*S.e*S.U+r false false*S.e*S.e^(2^7)=0 := by linear_combination z
  obtain ⟨aa,bb,cc,dd⟩ := four_terms f rt m large _ (rd _ _) (rd _ _) (rd _ _) (rd _ _) id
  apply hn
  funext ⟨i,j,t⟩
  have zr : r i j=0 := by
    cases i <;> cases j
    · exact dd
    · exact cc
    · exact bb
    · exact aa
  exact row_zero _ zr t

omit [CharP F 2] in
theorem reversed_square (f : Split S η p) (k : ℕ)
    (sm : k< S.J.natDegree) (gap : S.J.natDegree+k< S.U.natDegree)
    (w : Bool × Bool × Fin (k+1) → F) (hn : w≠0) :
    (∑ i, C (w i)*square S.J S.e S.U (S.e^S.ℓ) k i)≠0 := by
  let u : Bool × Bool × Fin (k+1) → F := fun z => w (z.2.1,z.1,z.2.2)
  have un : u≠0 := by
    intro z
    apply hn
    funext ⟨i,j,t⟩
    exact congrFun z (j,i,t)
  have ind := square_independent k f.un f.jn f.redU f.red (by rw [f.jd];omega) sm gap u un
  have eq : (∑ i,C (w i)*square S.J S.e S.U (S.e^S.ℓ) k i) =
      ∑ i,C (u i)*square S.U (S.e^S.ℓ) S.J S.e k i := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro t _
    unfold u square
    ring
  rw [eq]
  exact ind

omit [CharP F 2] in
theorem new_square_cut (S : Source F) (c k M : ℕ)
    (pj : Packed S 1 0 c S.J) (pe : Packed S 1 0 c S.e)
    (pu : Packed S 0 S.ℓ 0 S.U) (pv : Packed S 0 S.ℓ 0 (S.e^S.ℓ))
    (de : S.e.natDegree ≤ S.J.natDegree) (dv : (S.e^S.ℓ).natDegree ≤ S.U.natDegree)
    (ind : ∀ (w : Bool × Bool × Fin (k+1) → F), w≠0 →
        (∑ i, C (w i)*square S.J S.e S.U (S.e^S.ℓ) k i)≠0)
    (low : 3≤ S.ℓ) (high : S.J.natDegree+S.U.natDegree+k < (M+1)*3)
    (count : (c+k+1)*3 < 4*(k+1)) : Cut S M := by
  let P := square S.J S.e S.U (S.e^S.ℓ) k
  have pk (z) : Packed S 1 S.ℓ (c+k) (P z) := by
    have a : Packed S 1 0 c (pick S.J S.e z.1) := by unfold pick;split;exact pj;exact pe
    have b : Packed S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1) := by unfold pick;split;exact pu;exact pv
    simpa [P,square] using ((a.mul b).shift z.2.2.val).raise
      (show c+0+z.2.2.val ≤ c+k by omega)
  have top (z) : (P z).natDegree ≤ S.J.natDegree+S.U.natDegree+k := by
    apply natDegree_mul_le.trans
    apply Nat.add_le_add
    · apply natDegree_mul_le.trans
      exact Nat.add_le_add (by unfold pick;split;exact le_rfl;exact de)
        (by unfold pick;split;exact le_rfl;exact dv)
    · rw [natDegree_X_pow];omega
  have count' : (c+k+1)*3 < Fintype.card (Bool × Bool × Fin (k+1)) := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  obtain ⟨p,hp,dp,cut⟩ := interpolateWith S P 1 S.ℓ (c+k) 3 _ pk top
    ind low count'
  exact ⟨3,by decide,p,hp,dp.trans_lt high,cut⟩

end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end UnitOfZ45Square

-- Source unit Z45Joint.lean
section UnitOfZ45Joint
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] [CharP F 2]
variable {S : Source F} {η : BF64 →+* F} {p : F[X]}
variable {a b c Zp W : F[X]}
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)

theorem cut_card {M : ℕ} (a : Cut S M) {R : Finset F} (rt : Joint S R) : R.card≤ M := by
  obtain ⟨r,rp,q,qn,qd,eq⟩ := a
  have cut (x : F) (hx : x∈R) : r ≤ q.rootMultiplicity x := by
    obtain ⟨j,u,e⟩ := rt x hx
    apply (le_rootMultiplicity_iff qn).mpr
    have d := Universal.mul S r q eq (RingHom.id F) x
      (by simpa using j) (by simpa using u) (by simpa using e)
    simpa using d
  have a := (Finset.sum_le_sum cut).trans (sum_multiplicities_le_degree q R)
  rw [Finset.sum_const,smul_eq_mul] at a
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (a.trans_lt qd))

theorem joint_128 [IsAlgClosed F] (f : Split S η p) {R : Finset F} (rt : Joint S R)
    (bound : S.U.natDegree≤29000) : 3*R.card≤23000+S.U.natDegree := by
  by_cases sm : S.U.natDegree≤15104
  · have a := cut_card (f.cap32 sm) rt
    omega
  by_cases low : R.card≤900
  · omega
  have d := f.top
  have dj := f.jd
  by_cases mid : S.U.natDegree≤18400
  · obtain ⟨pj,pe,pu,pv⟩ := f.pack (c:=288) (by omega)
    have a := new_square_cut S 288 900 ((23000+S.U.natDegree)/3) pj pe pu pv
      (by omega) (by rw [natDegree_pow,f.len];omega) (full_square f rt 900 (by decide) (by omega) (by omega))
      (by rw [f.len];decide) (by omega) (by decide)
    have c := cut_card a rt
    omega
  obtain ⟨pj,pe,pu,pv⟩ := f.pack (c:=454) (by omega)
  have a := new_square_cut S 454 1500 ((23000+S.U.natDegree)/3) pj pe pu pv
    (by omega) (by rw [natDegree_pow,f.len];omega) (reversed_square f _ (by omega) (by omega))
    (by rw [f.len];decide) (by omega) (by decide)
  have c := cut_card a rt
  omega

end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end UnitOfZ45Joint

-- Source unit Z45Jet.lean
section UnitOfZ45Jet
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] [CharP F 2]
variable {S : Source F} {η : BF64 →+* F} {p : F[X]}
variable {a b c Zp W : F[X]}
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)

theorem finish_joint [IsAlgClosed F] (f : Split S η p) {R : Finset F} (rt : Joint S R) :
    3*R.card≤23000+S.U.natDegree := by
  by_cases small : S.U.natDegree≤29000
  · exact joint_128 f rt small
  have high : R.card≤ S.J.natDegree := by
    by_contra! h
    exact f.jn (vanish_on S.J R h (fun x hx => (rt _ hx).1))
  have top := f.top
  rw [f.jd] at high
  omega

theorem make_split (η : BF64 →+* F) (u v M : F[X])
    (un : u≠0) (vn : v≠0) (red : IsCoprime u v)
    (sm : u.natDegree=v.natDegree+16384)
    (eq : M=linear η low5+(linear η high5)^(2^7)) :
    ∃ (S : Source F) (p : F[X]), Split S η p ∧ S.J=u ∧ S.e=v ∧
      S.U=M*v^(2^7)+u^(2^7) := by
  let Lp := linear η low5
  let Hp := linear η high5
  let p:=u+Hp*v
  let U:=M*v^(2^7)+u^(2^7)
  let S : Source F := ⟨v,u,U,2^7⟩
  have ej : u=Hp*v+p := by
    unfold p
    linear_combination -(Hp*v)*CharTwo.two_eq_zero (R:=F[X])
  have eu : U=Lp*v^(2^7)+p^(2^7) := by
    unfold U p
    rw [eq,add_pow_char_pow _ _ 2,mul_pow]
    unfold Lp Hp
    ring
  have dt : Lp.natDegree=64 := linear_degree η low5 6 (by decide) (by decide +kernel)
  have ln : Lp≠0 := by intro n;rw [n,natDegree_zero] at dt;omega
  have top : U.natDegree=max (128*v.natDegree+64) (128*p.natDegree) := by
    have d1 : (Lp*v^(2^7)).natDegree=128*v.natDegree+64 := by
      rw [natDegree_mul ln (pow_ne_zero _ vn),dt,natDegree_pow,add_comm]
      rfl
    have d2 : (p^(2^7)).natDegree=128*p.natDegree := natDegree_pow _ _
    rw [eu]
    rcases lt_or_gt_of_ne (show (Lp*v^(2^7)).natDegree≠(p^(2^7)).natDegree by omega) with lt|gt
    · rw [natDegree_add_eq_right_of_natDegree_lt lt,d2,max_eq_right (by omega)]
    · rw [natDegree_add_eq_left_of_natDegree_lt gt,d1,max_eq_left (by omega)]
  have nz : U≠0 := by intro n;rw [n,natDegree_zero] at top;omega
  have cop : IsCoprime U (v^(2^7)) := by
    have r : IsCoprime (u^(2^7)) (v^(2^7)) := red.pow
    obtain ⟨a,b,t⟩ := r
    refine ⟨a,b-a*M,?_⟩
    unfold U
    linear_combination t
  exact ⟨S,p,⟨rfl,⟨7,rfl⟩,un,vn,nz,red,cop,add_linear _ _,add_linear _ _,ej,eu,sm,top⟩,
    rfl,rfl,rfl⟩

theorem make_jet [IsAlgClosed F] (η : BF64 →+* F) (M B J D : F[X]) (μ : F)
    (eq : M=linear η low5+(linear η high5)^(2^7))
    (deg : M.natDegree=2097152) (dn : D≠0) (jn : J≠0)
    (mn : M≠0) (nn : μ≠0)
    (small : B.natDegree≤200000)
    (id : J=M*D+C μ*B) (zero : ∀ i, i < 7 → hasseD (2^i) J D=0) :
    ∃ (S : Source F) (p g : F[X]), Split S η p ∧ g≠0 ∧
      J=g*S.J^(2^7) ∧ D=g*S.e^(2^7) ∧ S.U.natDegree+g.natDegree=B.natDegree := by
  obtain ⟨g,u,v,gn,un,vn,cop,hj,hd⟩ := pair_frob J D jn dn 7 zero
  have lo : (C μ*B).natDegree<(M*D).natDegree := by
    rw [natDegree_C_mul nn,natDegree_mul mn dn,deg];omega
  have sz : u.natDegree=v.natDegree+16384 := by
    have deg' : J.natDegree=(M*D).natDegree := by
      rw [id,natDegree_add_eq_left_of_natDegree_lt lo]
    rw [natDegree_mul mn dn,hj,hd,natDegree_mul gn (pow_ne_zero _ un),
      natDegree_mul gn (pow_ne_zero _ vn),natDegree_pow,natDegree_pow,deg] at deg'
    norm_num at deg'
    omega
  obtain ⟨S,p,f,us,vs,hu⟩ := make_split η u v M un vn cop sz eq
  have src : S.U*g=C μ*B := by
    rw [hu]
    rw [hj,hd] at id
    linear_combination id + M*(g*v^(2^7))*CharTwo.two_eq_zero (R:=F[X])
  have degs := congrArg natDegree src
  rw [natDegree_mul f.un gn,natDegree_C_mul nn] at degs
  exact ⟨S,p,g,f,gn,by rw [us,hj],by rw [vs,hd],degs⟩

end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end UnitOfZ45Jet
