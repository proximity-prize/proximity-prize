import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertPrice51
set_option linter.all false
set_option Elab.async false
section
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L

/-- Test the projected mass against a second form. The second form may have
higher order at the sample points. Symmetry of the kernel lets us transfer
the bound to any test path by projecting the path itself. -/
theorem Paths.uDjY {Γ I A:Type} [Fintype I] [Fintype A] (p:Paths Γ)
 (y:I→Γ) (r:I→ℝ) (b:ℝ) (bn:0≤b) (α:A→Γ)
 (bd:∀i,p.run y r (y i)≤b+∑j,p.d (y i) (α j)) (s:Γ):
 p.run y r s≤b+∑j,p.d s (α j):=by
 obtain ⟨w,wn,we,wu,wt⟩:=p.root y s
 have dual:p.run y r s=∑i,p.run y r (y i)*w i:=by
  simp only[Paths.run,Finset.sum_mul]
  rw[Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
  apply Finset.sum_congr rfl
  intro i _
  rw[p.sym s,←we i]
  simp only[Paths.run,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw[p.sym (y i)];ring
 rw[dual]
 apply le_trans (Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (bd i) (wn i)))
 simp only[add_mul,Finset.sum_add_distrib,←Finset.mul_sum]
 apply add_le_add (mul_le_of_le_one_right bn wt)
 simp only[Finset.sum_mul]
 rw[Finset.sum_comm]
 apply Finset.sum_le_sum
 intro j _
 apply le_trans _ ((wu (α j)).trans_eq (p.sym _ _))
 apply Finset.sum_le_sum
 intro i _
 rw[p.sym (y i)]

namespace Inputs
variable {I:Type} [Fintype I] {g B f:L[X][X]} {d e:ℕ} {P Q:I→ L[X]}
 {a p k M:I→ℕ} {w:ℕ}
theorem uAmm [Infinite L] {a₁:I→ℕ} {w₁:ℕ} (v:Inputs g B d e P Q a k M)
 (m:Measure L) (pos:∀i,0< M i)
 {R:ℝ} (rp:0<R) (mr:∀i,(M i:ℝ)≤R)
 (fd:f.natDegree≤5) (pay:∀i,X^(a₁ i)∣form f 5 (P i) (Q i))
 (tr:Trial f 5 P Q p w₁) (cash:∀i,a₁ i≤M i)
 {r:I→ℝ} (rn:∀i,0≤r i) (rv:∀i,(Point.paths m).run (v.tag m pos) r (v.tag m pos i)=(a₁ i:ℝ)):
 ∑i,r i*p i≤(w₁:ℝ):=by
 rcases tr with zero|⟨T,tn,td,eq⟩
 ·simp[zero]
 obtain ⟨F⟩:=fac_any m (show f≠0 by intro z;apply tn;rw[form_one _ _ _ fd,z,eval_zero]) fd
 let s:Point m:=⟨⟨ι T,ι 1,richV.pol m _,richV.pol m _,
   Or.inr (normalized m (by simp))⟩,1,one_pos⟩
 have ns:form (f.map ι) 5 s.pt.x s.pt.y≠0:=by
  change form (f.map ι) 5 (ι T) (ι 1)≠0
  rw[←form_map];exact inj0 tn
 have q:m.val F.z+∑j,s.depth (F.points R rp j)≤(w₁:ℝ):=by
  apply (F.upper _ _ rp ns).trans
  change m.val (form (f.map ι) 5 (ι T) (ι 1))≤_
  rw[←form_map,m.pol tn];exact_mod_cast td
 have aux (i:I):(Point.paths m).run (v.tag m pos) r (v.tag m pos i)≤
     m.val F.z+∑j,(Point.paths m).d (v.tag m pos i) (F.points R rp j):=by
  rw[rv]
  have cap:(a₁ i:ℝ)≤(M i:ℝ):=by exact_mod_cast cash i
  apply F.lower (v.tag m pos i) (inj0 (v.qn i)) _ rp cap (cap.trans (mr i))
  have r0:=atLeast m (pay i)
  rw[form_map] at r0
  exact r0
 apply le_trans _ (((Point.paths m).uDjY (v.tag m pos) r (m.val F.z) F.nn (F.points R rp) aux s).trans q)
 apply Finset.sum_le_sum
 intro i _
 rw[mul_comm,eq]
 apply mul_le_mul_of_nonneg_right _ (rn i)
 split
 case isFalse=>simpa using (Point.paths m).nn s (v.tag m pos i)
 rename_i e
 have one:(1:ℝ)≤(M i:ℝ):=by exact_mod_cast pos i
 rw[Nat.cast_one]
 apply (Point.spec _ _ _).mpr
 refine ⟨le_rfl,one,?_⟩
 change richV m (ι T*ι (Q i)-ι 1*ι (P i)) 1
 rw[←map_mul,←map_mul,←map_sub]
 have dvd:X^1∣T*Q i-1*P i:=by
  rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,one_mul]
  exact sub_eq_zero.mpr e.symm
 simpa using atLeast m dvd

end Inputs
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end
section
section
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucD ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] [Infinite L]
variable {I:Type} {P Q:I→ L[X]} {p:I→ℕ} {x:L} {f h H:L[X][X]}

/-- If the fifth order condition fails, avoid the finitely many tangent
directions on the exceptional divisor. The resulting section detects the
order of the original polynomial. -/
theorem uAl6 (bad:¬OrdinaryOrder (f.comp (C (C x)+X)) 5):
 ∃T:L[X],T.eval 0=x∧¬X^5∣f.eval T:=by
 let B:=f.comp (C (C x)+X)
 have nz:B≠0:=by
  intro h
  apply bad
  change OrdinaryOrder B 5
  rw[h]
  intro i j _
  simp
 obtain ⟨m,ord,strict⟩:=uAjN B nz
 have small:m<5:=by
  by_contra! large
  exact bad (uAGx B large ord)
 obtain ⟨V,eq⟩:=upL B m ord
 have vn:=uxE B V m ord strict eq
 obtain ⟨u,hu⟩:=Infinite.exists_notMem_finset (residue V).roots.toFinset
 have vu:(residue V).eval u≠0:=fun h=>hu (Multiset.mem_toFinset.mpr ((mem_roots vn).mpr h))
 refine ⟨C x+X*C u,by simp,?_⟩
 have ev:(blow B).eval (C u)=f.eval (C x+X*C u):=by
  simp only [blow,coe_compRingHom,eval_comp,eval_mul,eval_C,eval_X,B,eval_add]
 intro h
 rw[←ev,eq,eval_mul,eval_pow,eval_C] at h
 have v:X^(m+1)∣X^m*V.eval (C u):=(pow_dvd_pow _ small).trans h
 rw[pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero),X_dvd_iff,
    coeff_zero_eq_eval_zero,ute,eval_C] at v
 exact vu v

theorem uCBS (fd:f.natDegree≤5) (hd:H.natDegree=4)
 (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
 (fac:h=C (X^1)*H)
 (q:¬OrdinaryOrder (f.comp (C (C x)+X)) 5∨¬OrdinaryOrder (h.comp (C (C x)+X)) 5):
 Trial f 5 P Q p 4∨Trial H 4 P Q p 3:=by
 rcases q with q|q
 ·obtain ⟨T,te,no⟩:=uAl6 q
  have nn:f.eval T≠0:=by intro z;exact no (z ▸ dvd_zero _)
  have td:(f.eval T).rootMultiplicity 0≤4:=by
   by_contra! high
   apply no
   simpa using (le_rootMultiplicity_iff (a:=(0:L)) nn).mp (show 5≤(f.eval T).rootMultiplicity 0 by omega)
  exact .inl (.inr ⟨T,by rwa [form_one _ _ _ fd],by rwa [form_one _ _ _ fd],fun i=>by rw[te,hit]⟩)
 obtain ⟨T,te,no⟩:=uAl6 q
 right
 apply makeTrial hd hit
 refine ⟨T,te,?_⟩
 intro dv
 apply no
 rw[fac,eval_mul,eval_C,show (5:ℕ)=1+(3+1) by decide,pow_add]
 exact mul_dvd_mul dvd_rfl dv
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "ι" => emb L
variable {I:Type} [Fintype I]
section
theorem uCNO {D:I→I→ℝ} {a p r t:I→ℝ} {V c η e res ρ W:ℝ}
 (sym:∀i j,D i j=D j i)
 (vr:∀i,potential D r i=a i) (vt:∀i,potential D t i=1)
 (bill:∑i,(3*a i+V+c*p i)*r i≤res)
 (ect:∑i,(3*a i+W+c*p i)*t i≤e)
 (le:c≤6*η)
 (cov:∀u:I→ℝ,0≤η^2*ρ+2*η*(∑i,u i*p i)+∑i,u i*(∑j,D i j*u j)):
 3*∑i,r i+W*∑i,t i+c*∑i,t i*p i≤e ∧
 ∀z l:ℝ,6*z*∑i,a i+6*z*η*∑i,p i-res-3*z^2*∑i,∑j,D i j≤
  3*η^2*ρ+(6*η-c)*∑i,r i*p i-V*∑i,r i+
   6*l*((∑i,r i)-z*Fintype.card I+η*∑i,t i*p i)+3*l^2*∑i,t i:=by
 have dual:(∑i,a i*t i)=∑i,r i:=by
  simp only[←vr,potential,Finset.sum_mul]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
   _=potential D t j*r j:=by
    simp only[potential,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw[sym i j]; ring
   _=_:=by rw[vt,one_mul]
 constructor
 ·apply le_trans _ ect
  rw[←dual]
  simp only[Finset.mul_sum,←Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl (fun i _=>by ring))
 intro z l
 let v:=fun i=>r i+l*t i
 have ve (i:I):potential D v i=a i+l:=by
  calc
   _=potential D r i+l*potential D t i:=by
    simp only[potential,v,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
   _=_:=by rw[vr,vt,mul_one]
 have hit:(∑i,v i*p i)=(∑i,r i*p i)+l*∑i,t i*p i:=by
  simp only[v,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
 have pay:(∑i,(3*(a i+l)+c*p i)*v i) ≤
   res+(6*l-V)*∑i,r i+3*l^2*∑i,t i+c*l*∑i,t i*p i:=by
  rw[show (6*l-V)*∑i,r i=(3*l-V)*∑i,r i+3*l*∑i,a i*t i by rw[dual];ring]
  apply le_trans _ (add_le_add_left (add_le_add_left (add_le_add_left bill _) _) _)
  simp only[Finset.mul_sum,←Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl (fun i _=>by unfold v; ring))
 have h:=u1G v sym ve c _ _ η z ρ hit.le pay le cov
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
 linarith only[h]
theorem uD0S {I:Type} [Fintype I] {D:I→I→ℝ} {p:I→ℕ} {r:I→ℝ} {A ρ:ℝ}
 (dn:∀i j,0≤D i j) (pp:∀i,p i=0∨p i=1) (rn:∀i,0≤r i)
 (hb:∀i,p i=1→potential D r i≤A) (ap:0<A)
 (cov:∀η:ℝ,∀u:I→ℝ,0≤η^2*(ρ)+2*η*(∑i,u i*p i)+∑i,u i*(∑j,D i j*u j)):
 ∑i,r i*p i≤ρ*A:=by
 let w:=fun i=>r i*p i
 have nn (i:I):0≤w i:=mul_nonneg (rn _) (by positivity)
 have sm (i:I):w i≤r i:=by
  rcases pp i with h|h<;>simp[w,h,rn]
 have est:(∑i,w i*(∑j,D i j*w j))≤(∑i,w i)*A:=by
  rw[Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rcases pp i with h|h
  ·simp[w,h]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum
    (fun j _=>mul_le_mul_of_nonneg_left (sm j) (dn i j))).trans (hb i h)) (nn i)
 have id:(∑i,w i*p i)=∑i,w i:=by
  apply Finset.sum_congr rfl
  intro i _
  rcases pp i with h|h<;>simp[w,h]
 have b:=cov (-A) w
 rw[id] at b
 change ∑i,w i≤_
 apply le_of_mul_le_mul_left _ ap
 linarith only[b,est]
def uAGQ (p:I→ℕ) (ρ:ℝ) (pair:I→I→ℝ):Prop:=
 ∀η:ℝ,∀u:I→ℝ,0≤η^2*ρ+2*η*(∑i,u i*p i)+∑i,u i*(∑j,pair i j*u j)
namespace Inputs
variable {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]} {a p k M:I→ℕ} {w V c:ℕ}
theorem uAiK [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V)
  {f:L[X][X]} {s t₀ b₀:ℕ} (ts:t₀=1∨t₀=3) (vb:b₀≤V) (fd:f.natDegree≤s) (fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(t₀*a i+b₀)∣form f s (P i) (Q i))
  (η ρ:ℝ) (le:0≤6*η) (cov0:uAGQ p ρ (kernel P Q M)):
  ∃R T H U:ℝ,0≤R∧0≤T∧0≤H∧0≤U∧H≤R∧H≤w∧
   ((∃u:L[X][X],u.natDegree≤5 ∧ (∀i,X^(a i)∣form u 5 (P i) (Q i)) ∧ Trial u 5 P Q p 2)→H≤2) ∧
   U≤T∧U≤ρ ∧
   t₀*R+b₀*T≤s ∧
   ∀z l:ℝ,6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-
    ((resultant g B d e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j≤
     3*η^2*ρ+6*η*H-V*R+6*l*(R-z*Fintype.card I+η*U)+3*l^2*T:=by
 obtain ⟨m,_⟩:=uqR L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤ R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)=m.val h.z+
   ∑j,(Point.paths m).d (v.tag m pos i) (h.points R rp j):=v.exacts m pos h rp mr i
 obtain ⟨F⟩:=fac_any m (show f≠0 by intro z;apply fp;rw[z,Polynomial.map_zero]) fd
 have bf:(Point.paths m).basal (v.tag m pos) (fun i=>(t₀:ℝ)*a i+b₀) (F.points R rp):=by
  intro u
  refine ⟨F.points R rp,?_,le_rfl⟩
  rw[←F.noCost fd fp]
  intro i _
  have cap:(t₀:ℝ)*a i+b₀≤(M i:ℝ):=by
   have:=v.cap i
   rw[ks] at this
   exact_mod_cast (by rcases ts with rfl|rfl<;>omega:t₀*a i+b₀≤M i)
  apply F.lower (v.tag m pos i) (inj0 (v.qn i)) _ rp cap (cap.trans (mr i))
  have r0:=atLeast m (pay i)
  rw[form_map] at r0
  push_cast at r0
  exact r0
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ))
  (h.points R rp) (m.val h.z)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  h.nn ex (v.chargeRoot m pos h r rp mr) (v.chargeVert m pos h rp mr)
 obtain ⟨t,tn,tv,tu,tc⟩:=(Point.paths m).uARc (v.tag m pos) bf
 have pu (i:I):(p i:ℝ)≤1:=by
  rcases trial with q|⟨T,_,_,q⟩
  ·simp[q]
  rw[q];split <;>norm_num
 have bd (s:I→ℝ) (sn:∀i,0≤s i):∑i,s i*p i≤∑i,s i:=
  Finset.sum_le_sum (fun i _=>mul_le_of_le_one_right (sn i) (pu i))
 have lh:∑i,l i*p i≤(w:ℝ):=by
  simpa using trial.upper v m pos h rp (u:=0) le_rfl ln (by rw[add_zero];exact lu)
 have pp (i:I):p i=0∨p i=1:=by
  rcases trial with u|⟨_,_,_,u⟩
  ·exact .inl (u _)
  rw[u];split <;>simp
 unfold uAGQ at cov0
 rw[eq] at cov0 ⊢
 have th:∑i,t i*p i≤ρ:=by
  rw[←mul_one ρ]
  exact uD0S (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
    (fun _ _=>(Point.paths m).nn _ _) pp tn (fun i _=>(tv i).le) one_pos cov0
 let W:ℝ:=if t₀=1 then 3 else 1
 have bill:(∑i,(3*(a i:ℝ)+(V:ℝ)+0*p i)*l i)≤((resultant g B d e).rootMultiplicity 0:ℝ):=by
  apply le_trans _ (lc.trans _)
  ·apply Finset.sum_le_sum
   intro i _
   rw[ks]
   push_cast
   exact le_of_eq (by ring)
  have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  linarith only[eq]
 have ect:(∑i,(3*(a i:ℝ)+W*b₀+0*p i)*t i)≤W*s:=by
  rw[Fintype.card_fin] at tc
  have q:=mul_le_mul_of_nonneg_left tc (by unfold W;split <;>norm_num:0≤W)
  rw[Finset.mul_sum] at q
  apply le_trans _ q
  apply Finset.sum_le_sum
  intro i _
  rcases ts with rfl|rfl<;>norm_num[W]<;>exact le_of_eq (by ring)
 have a0:=uCNO (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)) (p:=fun i=>(p i:ℝ)) (r:=l) (t:=t) (V:=V) (c:=0)
  (fun _ _=>Point.sym _ _) lv tv bill ect le (cov0 η)
 refine ⟨∑i,l i,∑i,t i,∑i,l i*p i,∑i,t i*p i,
  Finset.sum_nonneg (fun i _=>ln i),Finset.sum_nonneg (fun i _=>tn i),
  Finset.sum_nonneg (fun i _=>mul_nonneg (ln i) (by positivity)),
  Finset.sum_nonneg (fun i _=>mul_nonneg (tn i) (by positivity)),
  bd l ln,lh,?_,bd t tn,th,?_,?_⟩
 ·rintro ⟨u,ud,up,trial2⟩
  have uc (i:I):a i≤M i:=by have:=v.cap i;omega
  simpa using v.uAmm m pos rp mr ud up trial2 uc ln lv
 ·have vv:=a0.1
  rcases ts with rfl|rfl<;>norm_num[W] at vv ⊢<;>linarith only[vv]
 simpa only [sub_zero] using a0.2
theorem uCV6 [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V)
  {f:L[X][X]} {s t₀ b₀:ℕ} (ts:t₀=1∨t₀=3) (vb:b₀≤V) (fd:f.natDegree≤s) (fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(t₀*a i+b₀)∣form f s (P i) (Q i))
  (η ρ:ℝ) (le:0≤6*η) (cov0:uAGQ p ρ (kernel P Q M)):
  ∃R T H U:ℝ,0≤R∧0≤T∧0≤H∧0≤U∧H≤R∧H≤w∧U≤T∧U≤ρ ∧
   t₀*R+b₀*T≤s ∧
   ∀z l:ℝ,6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-
    ((resultant g B d e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j≤
     3*η^2*ρ+6*η*H-V*R+6*l*(R-z*Fintype.card I+η*U)+3*l^2*T:=by
 obtain ⟨R,T,H,U,rn,tn,hn,un,hr,hw,_,ut,uo,vb',bill⟩:=
  v.uAiK pos trial ks ts vb fd fp pay η ρ le cov0
 exact ⟨R,T,H,U,rn,tn,hn,un,hr,hw,ut,uo,vb',bill⟩
end Inputs
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end
