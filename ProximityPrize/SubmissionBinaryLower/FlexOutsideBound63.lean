import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertPrice51

set_option Elab.async false
set_option linter.all false

section UnitAuxTransfer63
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L

/-- Test the projected mass against a second form. The second form may have
higher order at the sample points. Symmetry of the kernel lets us transfer
the bound to any test path by projecting the path itself. -/
theorem Paths.transfer63 {Γ I A:Type} [Fintype I] [Fintype A] (p:Paths Γ)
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
theorem testVia64 [Infinite L] {a₁:I→ℕ} {w₁:ℕ} (v:Inputs g B d e P Q a k M)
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
 apply le_trans _ (((Point.paths m).transfer63 (v.tag m pos) r (m.val F.z) F.nn (F.points R rp) aux s).trans q)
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

theorem dualPos63 [Infinite L] (v:Inputs g B d e P Q a a M) (pos:∀i,0< M i)
 (pm:∀i,2*p i≤M i) (sh:fan54 P Q p 1)
 (trial:Trial g d P Q p w) (fd:f.natDegree≤5) (pay:∀i,X^(a i)∣form f 5 (P i) (Q i))
 (tr:Trial f 5 P Q p 2) (η z:ℝ) (le:0≤6*η):
 6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-3*η^2*((1:ℝ)/2)+(0-6*η)*2≤
   ((resultant g B d e).rootMultiplicity 0:ℝ)+3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain ⟨m,_⟩:=measure_zero_exists L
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
 obtain ⟨l,ln,lv,_,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(a i:ℝ)) (fun i=>(a i:ℝ))
  (h.points R rp) (m.val h.z)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  h.nn ex (v.chargeRoot m pos h r rp mr) (v.chargeVert m pos h rp mr)
 have cov:=cover54 trial v.pq pm sh (.inl rfl) η
 norm_num only [Nat.cast_one] at cov
 rw[eq] at cov ⊢
 refine tangent54 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ _ (by simpa using v.testVia64 m pos rp mr fd pay tr (fun i=>by have:=v.cap i;omega) ln lv) ?_ le cov
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  exact le_of_eq (by ring)
 ·have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  linarith only[eq]
theorem dual63 [Infinite L] (v:Inputs g B d e P Q a a M)
 (pm:∀i,2*p i≤M i) (sh:fan54 P Q p 1)
 (trial:Trial g d P Q p w) (fd:f.natDegree≤5) (pay:∀i,X^(a i)∣form f 5 (P i) (Q i))
 (tr:Trial f 5 P Q p 2) (η z:ℝ) (le:0≤6*η):
 6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-3*η^2*((1:ℝ)/2)+(0-6*η)*2≤
   ((resultant g B d e).rootMultiplicity 0:ℝ)+3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0< M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬r i):(a i:ℝ)=0:=by
  have hc:=v.cap i
  rw[zero i hi] at hc
  simp[show a i=0 by omega]
 have sp (i:I) (hi:¬r i):(p i:ℝ)=0:=by
  have hc:=pm i;rw[zero i hi] at hc
  simp[show p i=0 by omega]
 have sn (i:I) (hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j hj=>by simp[kernel,zero j hj])
 rw[trim r _ sm,trim r _ sp,trim r _ sn]
 simp only[se]
 exact (v.restrict r).dualPos63 (fun i=>i.property) (fun i=>pm i) (sh.restrict r)
  (trial.restrict r) fd (fun i=>pay i) (tr.restrict r) η z le
end Inputs
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
end UnitAuxTransfer63

section UnitAuxExact64
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6407Prefix B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] [Infinite L]
variable {I:Type} {P Q:I→ L[X]} {p:I→ℕ} {x:L} {f h H:L[X][X]}

/-- If the fifth order condition fails, avoid the finitely many tangent
directions on the exceptional divisor. The resulting section detects the
order of the original polynomial. -/
theorem slopeExact64 (bad:¬OrdinaryOrder (f.comp (C (C x)+X)) 5):
 ∃T:L[X],T.eval 0=x∧¬X^5∣f.eval T:=by
 let B:=f.comp (C (C x)+X)
 have nz:B≠0:=by
  intro h
  apply bad
  change OrdinaryOrder B 5
  rw[h]
  intro i j _
  simp
 obtain ⟨m,ord,strict⟩:=ordinaryOrder_exists B nz
 have small:m<5:=by
  by_contra! large
  exact bad (ordinaryOrder_mono B large ord)
 obtain ⟨V,eq⟩:=blow_divisible B m ord
 have vn:=reduced_nonzero_of_exact B V m ord strict eq
 obtain ⟨u,hu⟩:=Infinite.exists_notMem_finset (residue V).roots.toFinset
 have vu:(residue V).eval u≠0:=fun h=>hu (Multiset.mem_toFinset.mpr ((mem_roots vn).mpr h))
 refine ⟨C x+X*C u,by simp,?_⟩
 have ev:(blow B).eval (C u)=f.eval (C x+X*C u):=by
  simp only [blow,coe_compRingHom,eval_comp,eval_mul,eval_C,eval_X,B,eval_add]
 intro h
 rw[←ev,eq,eval_mul,eval_pow,eval_C] at h
 have v:X^(m+1)∣X^m*V.eval (C u):=(pow_dvd_pow _ small).trans h
 rw[pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero),X_dvd_iff,
    coeff_zero_eq_eval_zero,eval_residue,eval_C] at v
 exact vu v

theorem exactTrial64 (fd:f.natDegree≤5) (hd:H.natDegree=4)
 (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
 (fac:h=C (X^1)*H)
 (q:¬OrdinaryOrder (f.comp (C (C x)+X)) 5∨¬OrdinaryOrder (h.comp (C (C x)+X)) 5):
 Trial f 5 P Q p 4∨Trial H 4 P Q p 3:=by
 rcases q with q|q
 ·obtain ⟨T,te,no⟩:=slopeExact64 q
  have nn:f.eval T≠0:=by intro z;exact no (z ▸ dvd_zero _)
  have td:(f.eval T).rootMultiplicity 0≤4:=by
   by_contra! high
   apply no
   simpa using (le_rootMultiplicity_iff (a:=(0:L)) nn).mp (show 5≤(f.eval T).rootMultiplicity 0 by omega)
  exact .inl (.inr ⟨T,by rwa [form_one _ _ _ fd],by rwa [form_one _ _ _ fd],fun i=>by rw[te,hit]⟩)
 obtain ⟨T,te,no⟩:=slopeExact64 q
 right
 apply makeTrial hd hit
 refine ⟨T,te,?_⟩
 intro dv
 apply no
 rw[fac,eval_mul,eval_C,show (5:ℕ)=1+(3+1) by decide,pow_add]
 exact mul_dvd_mul dvd_rfl dv
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
end UnitAuxExact64

section UnitDual67
set_option maxHeartbeats 1600000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "ι" => emb L
variable {I:Type} [Fintype I]
section
theorem halfDual60 {D:I→I→ℝ} {a p r t:I→ℝ} {V c η e res ρ W:ℝ}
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
 have h:=tangent54 v sym ve c _ _ η z ρ hit.le pay le cov
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
 linarith only[h]
theorem upperDual60 {I:Type} [Fintype I] {D:I→I→ℝ} {p:I→ℕ} {r:I→ℝ} {A ρ:ℝ}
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
def lowCover60 (p:I→ℕ) (ρ:ℝ) (pair:I→I→ℝ):Prop:=
 ∀η:ℝ,∀u:I→ℝ,0≤η^2*ρ+2*η*(∑i,u i*p i)+∑i,u i*(∑j,pair i j*u j)
namespace Inputs
variable {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]} {a p k M:I→ℕ} {w V c:ℕ}
theorem lowProjectedPair67 [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V)
  {f:L[X][X]} {s t₀ b₀:ℕ} (ts:t₀=1∨t₀=3) (vb:b₀≤V) (fd:f.natDegree≤s) (fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(t₀*a i+b₀)∣form f s (P i) (Q i))
  (η ρ:ℝ) (le:0≤6*η) (cov0:lowCover60 p ρ (kernel P Q M)):
  ∃R T H U:ℝ,0≤R∧0≤T∧0≤H∧0≤U∧H≤R∧H≤w∧
   ((∃u:L[X][X],u.natDegree≤5 ∧ (∀i,X^(a i)∣form u 5 (P i) (Q i)) ∧ Trial u 5 P Q p 2)→H≤2) ∧
   U≤T∧U≤ρ ∧
   t₀*R+b₀*T≤s ∧
   ∀z l:ℝ,6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-
    ((resultant g B d e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j≤
     3*η^2*ρ+6*η*H-V*R+6*l*(R-z*Fintype.card I+η*U)+3*l^2*T:=by
 obtain ⟨m,_⟩:=measure_zero_exists L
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
 obtain ⟨t,tn,tv,tu,tc⟩:=(Point.paths m).absorbZeroPlus (v.tag m pos) bf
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
 unfold lowCover60 at cov0
 rw[eq] at cov0 ⊢
 have th:∑i,t i*p i≤ρ:=by
  rw[←mul_one ρ]
  exact upperDual60 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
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
 have a0:=halfDual60 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)) (p:=fun i=>(p i:ℝ)) (r:=l) (t:=t) (V:=V) (c:=0)
  (fun _ _=>Point.sym _ _) lv tv bill ect le (cov0 η)
 refine ⟨∑i,l i,∑i,t i,∑i,l i*p i,∑i,t i*p i,
  Finset.sum_nonneg (fun i _=>ln i),Finset.sum_nonneg (fun i _=>tn i),
  Finset.sum_nonneg (fun i _=>mul_nonneg (ln i) (by positivity)),
  Finset.sum_nonneg (fun i _=>mul_nonneg (tn i) (by positivity)),
  bd l ln,lh,?_,bd t tn,th,?_,?_⟩
 ·rintro ⟨u,ud,up,trial2⟩
  have uc (i:I):a i≤M i:=by have:=v.cap i;omega
  simpa using v.testVia64 m pos rp mr ud up trial2 uc ln lv
 ·have vv:=a0.1
  rcases ts with rfl|rfl<;>norm_num[W] at vv ⊢<;>linarith only[vv]
 simpa only [sub_zero] using a0.2
theorem lowDual60 [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V)
  {f:L[X][X]} {s t₀ b₀:ℕ} (ts:t₀=1∨t₀=3) (vb:b₀≤V) (fd:f.natDegree≤s) (fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(t₀*a i+b₀)∣form f s (P i) (Q i))
  (η ρ:ℝ) (le:0≤6*η) (cov0:lowCover60 p ρ (kernel P Q M)):
  ∃R T H U:ℝ,0≤R∧0≤T∧0≤H∧0≤U∧H≤R∧H≤w∧U≤T∧U≤ρ ∧
   t₀*R+b₀*T≤s ∧
   ∀z l:ℝ,6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-
    ((resultant g B d e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j≤
     3*η^2*ρ+6*η*H-V*R+6*l*(R-z*Fintype.card I+η*U)+3*l^2*T:=by
 obtain ⟨R,T,H,U,rn,tn,hn,un,hr,hw,_,ut,uo,vb',bill⟩:=
  v.lowProjectedPair67 pos trial ks ts vb fd fp pay η ρ le cov0
 exact ⟨R,T,H,U,rn,tn,hn,un,hr,hw,ut,uo,vb',bill⟩
end Inputs
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end UnitDual67

section UnitFlexFan60
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "ι" => emb L
variable {I:Type} [Fintype I]
theorem flexible60 {D:I→I→ℝ} {a p r t:I→ℝ} {V c η e res:ℝ}
 (sym:∀i j,D i j=D j i)
 (vr:∀i,potential D r i=a i) (vt:∀i,potential D t i=1)
 (bill:∑i,(3*a i+V+c*p i)*r i≤res)
 (ect:∑i,(3*a i+V+c*p i)*t i≤e)
 (le:c≤6*η)
 (cov:∀u:I→ℝ,0≤η^2+2*η*(∑i,u i*p i)+∑i,u i*(∑j,D i j*u j)):
 3*∑i,r i+V*∑i,t i+c*∑i,t i*p i≤e ∧
 ∀z l:ℝ,6*z*∑i,a i+6*z*η*∑i,p i-res-3*z^2*∑i,∑j,D i j≤
  3*η^2+(6*η-c)*∑i,r i*p i-V*∑i,r i+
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
 have h:=tangent v sym ve c _ _ η z hit.le pay le cov
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
 linarith only[h]
namespace Inputs
variable {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]} {a p k M:I→ℕ} {w V c:ℕ}
theorem flexPos60 [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,p i≤ M i) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η:ℝ) (le:(c:ℝ)≤6*η):
  ∃R T H U:ℝ,0≤R∧0≤T∧0≤H∧0≤U∧H≤R∧H≤w∧U≤T∧U≤1 ∧
   3*R+V*T+c*U≤e ∧
   ∀z l:ℝ,6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-
    ((resultant g B d e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j≤
     3*η^2+(6*η-c)*H-V*R+6*l*(R-z*Fintype.card I+η*U)+3*l^2*T:=by
 obtain ⟨m,_⟩:=measure_zero_exists L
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
 obtain ⟨β,hβ⟩:=v.chargeExtra m pos vert.2 rp mr vert.1
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ))
  (h.points R rp) (m.val h.z)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  h.nn ex (v.chargeRoot m pos h r rp mr) (fun _=>⟨β,hβ⟩)
 obtain ⟨t,tn,tv,tu,tc⟩:=(Point.paths m).absorbZeroPlus (v.tag m pos) hβ
 have pu (i:I):(p i:ℝ)≤1:=by
  rcases trial with q|⟨T,_,_,q⟩
  ·simp[q]
  rw[q];split <;>norm_num
 have bd (s:I→ℝ) (sn:∀i,0≤s i):∑i,s i*p i≤∑i,s i:=
  Finset.sum_le_sum (fun i _=>mul_le_of_le_one_right (sn i) (pu i))
 have lh:∑i,l i*p i≤(w:ℝ):=by
  simpa using trial.upper v m pos h rp (u:=0) le_rfl ln (by rw[add_zero];exact lu)
 have th:∑i,t i*p i≤(1:ℝ):=by
  rcases trial with q|⟨T,_,_,eq⟩
  ·simp[q]
  let s:Point m:=⟨⟨ι T,ι 1,richV.pol m _,richV.pol m _,
    Or.inr (normalized m (by simp))⟩,1,one_pos⟩
  apply le_trans _ (tu s)
  apply Finset.sum_le_sum
  intro i _
  rw[mul_comm,eq]
  apply mul_le_mul_of_nonneg_right _ (tn i)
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
 have cov:=trial.covered v.pq pm η
 rw[eq] at cov ⊢
 refine ⟨∑i,l i,∑i,t i,∑i,l i*p i,∑i,t i*p i,
  Finset.sum_nonneg (fun i _=>ln i),Finset.sum_nonneg (fun i _=>tn i),
  Finset.sum_nonneg (fun i _=>mul_nonneg (ln i) (by positivity)),
  Finset.sum_nonneg (fun i _=>mul_nonneg (tn i) (by positivity)),
  bd l ln,lh,bd t tn,th,?_⟩
 apply flexible60 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)) (p:=fun i=>(p i:ℝ)) (r:=l) (t:=t) (V:=V)
  (fun _ _=>Point.sym _ _) lv tv _ _ le cov
 ·apply le_trans _ (lc.trans _)
  ·apply Finset.sum_le_sum
   intro i _
   rw[ks]
   push_cast
   exact le_of_eq (by ring)
  have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  linarith only[eq]
 ·rw[Fintype.card_fin] at tc
  apply le_trans _ tc
  apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
end Inputs
def zFlex60 (e:ℕ):ℝ:=if e=13 then 191/25 else 222/25
def etaFlex60 (e:ℕ):ℝ:=if e=13 then 12/5 else 161/50
def recovery60 (e:ℕ):ℝ:=if e=13 then 801/100 else if e=14 then 85567/5000 else 23/2
theorem flexBound60 {e g:ℕ} (lo:13≤e) (he:e≤15) (hg:0<g)
 {R T H U S:ℝ} (un:0≤U)
 (hr:H≤R) {F:ℝ} (fnn:0≤F) (hw:H≤3∨2≤g∨14≤F) (ut:U≤T) (uo:U≤1)
 (vol:3*R+2*(g:ℝ)*T+U≤e)
 (bound:∀l:ℝ,S≤2-18*etaFlex60 e+recovery60 e*g+(6*etaFlex60 e-1)*H-2*g*R+
   6*l*(R-zFlex60 e+etaFlex60 e*U)+3*l^2*T):S≤F:=by
 by_cases small:g≤3
 ·have smallcase (g1:g=1):S≤F:=by
   subst g
   interval_cases e
   ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound hw
    rcases hw with hw|hw
    ·linarith only[bound (1),vol,un,hr,hw,ut,uo,fnn]
    ·linarith only[bound (1),vol,un,hr,hw,ut,uo,fnn]
   ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound hw
    rcases hw with hw|hw
    ·linarith only[bound (133/100),vol,un,hr,hw,ut,uo,fnn]
    ·linarith only[bound (2),vol,un,hr,hw,ut,uo,fnn]
   ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound hw
    rcases hw with hw|hw
    ·linarith only[bound (1),vol,un,hr,hw,ut,uo,fnn]
    ·linarith only[bound (5/3),vol,un,hr,hw,ut,uo,fnn]
  rcases show g=1∨g=2∨g=3 by omega with h|rfl|rfl
  ·exact smallcase h
  ·interval_cases e
   ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound
    linarith only[bound (2),vol,un,hr,ut,uo,fnn]
   ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound
    linarith only[bound (133/50),vol,un,hr,ut,uo,fnn]
   ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound
    linarith only[bound (7/3),vol,un,hr,ut,uo,fnn]
  ·interval_cases e
   ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound
    linarith only[bound (2),vol,un,hr,ut,uo,fnn]
   ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound
    linarith only[bound (133/40),vol,un,hr,ut,uo,fnn]
   ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound
    linarith only[bound (3),vol,un,hr,ut,uo,fnn]
 have gg:(4:ℝ)≤g:=by exact_mod_cast (by omega:4≤g)
 have gn:0≤(g:ℝ):=by positivity
 have h:=bound (2*g/3)
 have k:=mul_le_mul_of_nonneg_left ut gn
 have gv:=mul_le_mul_of_nonneg_left vol gn
 interval_cases e
 all_goals norm_num[zFlex60,etaFlex60,recovery60] at h vol gv;linarith only[h,hr,vol,k,un,gg,fnn,gv]
def scope60 (h B:L[X][X]) (e:ℕ) (P Q:I→ L[X]) (a p:I→ℕ) (g:ℕ):ℝ:=
 let z:ℝ:=zFlex60 e/Fintype.card I
 6*z*∑i,(a i:ℝ)+6*z*etaFlex60 e*∑i,(p i:ℝ)+29-3*(etaFlex60 e+3)^2+
 recovery60 e*g-((resultant h B 4 e).rootMultiplicity 0:ℝ)-
 3*z^2*(∑i,∑j,kernel P Q (capW a p g 1) i j)
theorem thick60 [Nonempty I] [Infinite L] {h B:L[X][X]} {e g w:ℕ}
  {P Q:I→ L[X]} {a p:I→ℕ} (r:Repair h B e P Q a p w (2*g) (0+1) 0)
  (hg:0<g) (lo:13≤e) (he:e≤15) {F:ℝ} (fnn:0≤F) (hw:w≤3∨2≤g∨14≤F):scope60 h B e P Q a p g≤F:=by
 have cap (i:I):3*a i+2*g+(0+1)*p i≤capW a p g 1 i:=by unfold capW capV; omega
 have pm (i:I):p i≤capW a p g 1 i:=by unfold capW capV; omega
 have hv:0<2*g:=by omega
 obtain ⟨_,bn⟩:=r.extra hv
 have v:=r.inputs cap
 have hs:Seal h (C (X^0)*B) 4 e P Q a (demand a p (2*g) (0+1)):=by
  intro i
  obtain ⟨A,ad,dv,se,hits⟩:=r.patched i
  exact ⟨A,ad,dv,se hv,fun lt=>False.elim ((not_lt.mpr r.hdeg.ge) lt),hits⟩
 have en:((0+1:ℕ):ℝ)≤6*etaFlex60 e:=by unfold etaFlex60;split<;>norm_num
 obtain ⟨R,T,H,U,_,_,_,un,hr,hwt,ut,uo,vol,bd⟩:=v.flexPos60 (fun i=>by have:=cap i; omega) pm r.trial
  (c:=0+1) (V:=2*g) (fun _=>rfl) ⟨by simpa using bn,hs⟩ (etaFlex60 e) en
 norm_num at vol
 refine flexBound60 lo he hg un hr fnn (hw.imp_left (fun x=> hwt.trans (by exact_mod_cast x))) ut uo vol ?_
 intro l
 have b:=bd (zFlex60 e/Fintype.card I) l
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 rw[div_mul_cancel₀ _ n] at b
 rw[pow_zero,map_one,one_mul] at b
 norm_num at b
 unfold scope60
 linarith only[b]
theorem regular60 [Nonempty I] [Infinite L] {h B:L[X][X]} {e g u:ℕ}
  {P Q:I→ L[X]} {a p:I→ℕ} (r:Repair h B e P Q a p 3 (2*g) (u+1) u)
  (hu:u≤1) (lo:13≤e) (he:e≤15):scope60 h B e P Q a p g≤0:=by
 have cap (i:I):3*a i+2*g+(u+1)*p i≤capW a p g 1 i:=by
  unfold capW capV
  have:=Nat.mul_le_mul_right (p i) (show u+1≤2 by omega)
  omega
 have pm (i:I):p i≤capW a p g 1 i:=by unfold capW capV; omega
 rcases Nat.eq_zero_or_pos g with rfl|hg
 ·have rate:=r.tariff cap pm (etaFlex60 e) (zFlex60 e/Fintype.card I)
    (by push_cast;unfold etaFlex60;split<;>linarith only[show (u:ℝ)≤1 by exact_mod_cast hu])
  unfold scope60
  interval_cases e<;>norm_num[etaFlex60] at rate ⊢<;>linarith only[rate,show (u:ℝ)≤1 by exact_mod_cast hu]
 have eq: u=0:=(r.extra (by omega)).1
 subst u
 exact thick60 r hg lo he le_rfl (.inl le_rfl)
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
section
variable {I:Type} [Fintype I] {h H B:L[X][X]} {e d:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w c u b:ℕ}
theorem hueScope60 [Infinite L] [Nonempty I] (v:Wall h B e P Q a)
  (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:quotaV h B e P Q a)
  (unit:∀i,(Q i).eval 0≠0) (lo:0< d) (hi:c≤3*d+1)
  (trial:Trial H 4 P Q p w) (u:Cluster P Q p b)
  (η ζ z:ℝ) (qz:z=zFlex60 e) (hz:η=etaFlex60 e)
  (le:(c:ℝ)≤6*η+6*ζ)
  (exceed:(6*ζ≤(c:ℝ))∨∀i,p i=0→ shade a d i=0):
  scope60 h B e P Q a p 0≤6*z*(d-ζ)-(d:ℝ)*e +
   29-3*(η+3)^2+3*((η+ζ)^2+(b:ℝ)*ζ^2)-((c:ℝ)-6*η-6*ζ)*w:=by
 obtain ⟨_,eq,rc⟩:=v.reduce fac
 have pm (i:I):0< capW a p 0 1 i:=by unfold capW capV;have:=eq i;omega
 have zf:=(hueWall (p:=p) v fac pr fixed unit lo hi).hue51 (c:=c)
  pm trial u (fun _=>rfl) η ζ (z/Fintype.card I) le exceed
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((shade a d i:ℝ)+(d:ℝ)):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 subst η
 subst z
 unfold scope60
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero]
 have x:=div_mul_cancel₀ (zFlex60 e) n
 linarith only[zf,congrArg (fun t:ℝ=>t*d) x,congrArg (fun t:ℝ=>t*ζ) x]
end
section
variable {I:Type} [Fintype I] [Nonempty I] [Infinite L]
  {h H B:L[X][X]} {e d:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w c u b g:ℕ} {z:ℝ}
def tag60 (e:ℕ):ℝ:=max ((13:ℝ)-(e:ℝ)) 0
theorem tag60nn (top:e≤15):0≤tag60 e:=by
 exact le_max_right _ _
def debt60 (e d:ℕ) (peak deep:Prop):ℝ:=
 if d=0 then (if e=13 then 89/5 else 18) else if d=1 then (if peak then 37 else (if e=13 then 267/10 else 27)) else if deep then (if e=13 then 267/10 else 27)*d
 else if d=2 then (if e=13 then 267/10 else 27) else (if e=13 then 267/10 else 27)/3*(3*(d:ℝ)-4)

end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "ι" => emb L
variable {I:Type} [Fintype I]
namespace Inputs
variable {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]} {a p k M:I→ℕ} {w V c:ℕ}
theorem fifthPos60 [Infinite L] {D b extra:ℕ} (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,p i≤ M i) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+(3*D+extra))
  {f:L[X][X]} (fd:f.natDegree≤5) (fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(a i+D)∣form f 5 (P i) (Q i)) (cl:Cluster P Q p b)
  (η:ℝ) (le:0≤6*η):
  ∃R T H U:ℝ,H≤w∧U≤1∧T≤(b:ℝ)+1∧H≤R∧U≤T∧3*R+3*(D:ℝ)*T≤15 ∧0≤R ∧
   (D=1→(Trial f 5 P Q p 4∨Trial g d P Q p 3)→H+U≤4) ∧
   ∀z l:ℝ,6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-
    ((resultant g B d e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j≤
     3*η^2+6*η*H-(3*(D:ℝ)+extra)*R+6*l*(R-z*Fintype.card I+η*U)+3*l^2*T:=by
 obtain ⟨m,_⟩:=measure_zero_exists L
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
 have bf:(Point.paths m).basal (v.tag m pos) (fun i=>(a i:ℝ)+D) (F.points R rp):=by
  intro u
  refine ⟨F.points R rp,?_,le_rfl⟩
  rw[←F.noCost fd fp]
  intro i _
  have cap:(a i:ℝ)+D≤(M i:ℝ):=by
   have:=v.cap i
   rw[ks] at this
   exact_mod_cast (by omega:a i+D≤M i)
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
 obtain ⟨t,tn,tv,tu,tc⟩:=(Point.paths m).absorbZeroPlus (v.tag m pos) bf
 have pu (i:I):(p i:ℝ)≤1:=by
  rcases trial with q|⟨T,_,_,q⟩
  ·simp[q]
  rw[q];split <;>norm_num
 have bd (s:I→ℝ) (sn:∀i,0≤s i):∑i,s i*p i≤∑i,s i:=
  Finset.sum_le_sum (fun i _=>mul_le_of_le_one_right (sn i) (pu i))
 have lh:∑i,l i*p i≤(w:ℝ):=by
  simpa using trial.upper v m pos h rp (u:=0) le_rfl ln (by rw[add_zero];exact lu)
 have th:∑i,t i*p i≤(1:ℝ):=by
  rcases trial with q|⟨T,_,_,eq⟩
  ·simp[q]
  let s:Point m:=⟨⟨ι T,ι 1,richV.pol m _,richV.pol m _,
    Or.inr (normalized m (by simp))⟩,1,one_pos⟩
  apply le_trans _ (tu s)
  apply Finset.sum_le_sum
  intro i _
  rw[mul_comm,eq]
  apply mul_le_mul_of_nonneg_right _ (tn i)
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
 have cov:=trial.covered v.pq pm η
 rw[eq] at cov ⊢
 have two:∑i,t i≤(b:ℝ)+1:=by
  have gr:=cl.gram v.pq pos 0 (-1) t
  rw[eq] at gr
  have vt (i:I):(∑j,(Point.paths m).d (v.tag m pos i) (v.tag m pos j)*t j)=1:=tv i
  simp only[vt,mul_one,zero_mul,zero_add,mul_neg,Finset.sum_neg_distrib,Nat.cast_one] at gr
  linarith only[gr]
 let res:ℝ:=(resultant g B d e).rootMultiplicity 0
 have bill:(∑i,(3*(a i:ℝ)+3*D+0*p i)*l i)≤res-(extra:ℝ)*∑i,l i:=by
  rw[le_sub_iff_add_le,Finset.mul_sum,←Finset.sum_add_distrib]
  apply le_trans _ (lc.trans _)
  ·apply Finset.sum_le_sum
   intro i _
   rw[ks]
   push_cast
   exact le_of_eq (by ring)
  have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  unfold res
  linarith only[eq]
 have ect:(∑i,(3*(a i:ℝ)+3*D+0*p i)*t i)≤15:=by
  rw[Fintype.card_fin] at tc
  norm_num at tc
  convert mul_le_mul_of_nonneg_left tc (by norm_num:(0:ℝ)≤3) using 1
  ·rw[Finset.mul_sum]
   exact Finset.sum_congr rfl (fun i _=>by ring)
  norm_num
 have a0:=flexible60 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)) (p:=fun i=>(p i:ℝ)) (r:=l) (t:=t) (V:=3*(D:ℝ)) (c:=0)
  (fun _ _=>Point.sym _ _) lv tv bill ect le cov
 refine ⟨∑i,l i,∑i,t i,∑i,l i*p i,∑i,t i*p i,lh,th,two,bd l ln,bd t tn,by simpa using a0.1,Finset.sum_nonneg (fun i _=>ln i),?_,?_⟩
 ·intro hd tt
  rcases tt with tf|tg
  ·let y:=v.tag m pos
   let w:I→ℝ:=fun i=>l i+t i
   have ww (i:I):0≤w i:=add_nonneg (ln i) (tn i)
   have cash (i:I):a i+D≤M i:=by have:=v.cap i;rw[ks] at this;omega
   have wv (i:I):(Point.paths m).run y w (y i)=((a i+D:ℕ):ℝ):=by
    rw[Nat.cast_add,hd,Nat.cast_one,←lv i,←tv i]
    simp only[Paths.run,w,y,mul_add,Finset.sum_add_distrib]
   have bound:=v.testVia64 m pos rp mr fd pay tf cash ww wv
   simpa only[w,add_mul,Finset.sum_add_distrib,Nat.cast_ofNat] using bound
  have b3:∑i,l i*p i≤(3:ℝ):=by
   simpa using tg.upper v m pos h rp (u:=0) le_rfl ln (by rw[add_zero];exact lu)
  linarith only[th,b3]
 intro z l0
 change _-res-_≤_
 linarith only[a0.2 z l0]
end Inputs
variable {h H B f:L[X][X]} {e:ℕ} {P Q:I→ L[X]} {a p:I→ℕ} {x:L}
variable [Infinite L] [Nonempty I]
theorem heavyQuote62 {d w b D:ℕ} (hd:D≤d) (dp:0<d) (q:(D=1∧d=1∧w≤4)∨(D=d∧(d=2∧w=2∨2≤d∧(d=2→w≠2)))) (v:Wall h B e P Q a)
  (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:quotaV h B e P Q a) (unit:∀i,(Q i).eval 0≠0)
  (lo:13≤e) (he:e≤15)
  (trial:Trial H 4 P Q p w) (cl:Cluster P Q p b)
  (fd:f.natDegree≤5) (fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(a i)∣form f 5 (P i) (Q i))
  (peak:Prop) (test:d=1→¬peak→Trial f 5 P Q p 4∨Trial H 4 P Q p 3):
  scope60 h B e P Q a p 0≤(if d=1∧peak then 37 else (if e=13 then 267/10 else 27)*(d:ℝ))-
    (if 3≤d then (if e=13 then 267/10 else 27)/3*4 else if d=2∧w=2 then (if e=13 then 267/10 else 27) else 0):=by
 obtain ⟨_,eq,rc⟩:=v.reduce fac
 have pos (i:I):0<capW a p 0 1 i:=by unfold capW;omega
 have pm (i:I):p i≤capW a p 0 1 i:=by unfold capW capV;omega
 have zf:=(hueWall (p:=p) (c:=3*D+1) v fac pr fixed unit dp (by omega)).fifthPos60 (D:=D) (extra:=1)
  pos pm trial (fun _=>rfl) fd fp (fun i=>dvd_trans (pow_dvd_pow _ (show shade a d i+D≤a i by have:=eq i;omega)) (pay i))
  cl (etaFlex60 e) (by unfold etaFlex60;split<;>norm_num)
 obtain ⟨R,T,A,U,hu,hz,_,ar,tu,hr,rn,sharp,paid⟩:=zf
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((shade a d i:ℝ)+(d:ℝ)):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 unfold scope60
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,mul_zero,zero_mul,add_zero]
 have dz:=div_mul_cancel₀ (zFlex60 e) n
 rw[mul_add,show 6*(zFlex60 e/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*d)=6*zFlex60 e*d by rw[←mul_assoc,mul_assoc 6 _ _,dz]]
 rcases q with ⟨rfl,rfl,l⟩|⟨rfl,l⟩
 ·by_cases big:peak
  case neg=>
   have b4:=sharp rfl (test rfl big)
   have h:=paid (zFlex60 e/Fintype.card I) 1
   rw[dz] at h
   interval_cases e<;>norm_num[zFlex60,etaFlex60,big] at h hr ⊢<;>linarith only[h,b4,hr,rn]
  have h:=paid (zFlex60 e/Fintype.card I) (if e=13 then 3/2 else 89/50)
  rw[dz] at h
  have h4:A≤4:=hu.trans (by exact_mod_cast l)
  interval_cases e<;>norm_num[zFlex60,etaFlex60,big] at h hr ⊢<;>linarith only[h,h4,ar,hz,hr,tu]
 rcases l with ⟨rfl,rfl⟩|l
 ·have h:=paid (zFlex60 e/Fintype.card I) (if e=13 then 221/100 else 139/50)
  rw[dz] at h
  interval_cases e<;>norm_num[zFlex60,etaFlex60] at h hu hr ⊢<;>linarith only[h,hu,ar,hz,hr,tu]
 obtain ⟨l,not2⟩:=l
 have h1:¬(D=1∧peak):=by omega
 have h2:¬(D=2∧w=2):=by omega
 rw[if_neg h1,if_neg h2]
 -- Retain the full vertical order in the volume inequality.
 have h:=paid (zFlex60 e/Fintype.card I) D
 rw[dz] at h
 have nn:(2:ℝ)≤D:=by exact_mod_cast l
 have dn:(0:ℝ)≤D:=by positivity
 have dr:=mul_le_mul_of_nonneg_left hr dn
 have dt:=mul_le_mul_of_nonneg_left tu dn
 by_cases dl:3≤D
 ·rw[if_pos dl]
  have dn3:(3:ℝ)≤D:=by exact_mod_cast dl
  interval_cases e<;>norm_num[zFlex60,etaFlex60] at h ⊢<;>linarith only[h,ar,hr,dr,dt,dn3,rn]
 rw[if_neg dl]
 interval_cases e<;>norm_num[zFlex60,etaFlex60] at h ⊢<;>linarith only[h,ar,hr,dr,dt,nn,rn]
/-- A reduced direction outside the cubic contact locus has a trial of order two. -/
theorem slopeTwo63 {a b c:L[X]} {x:L} (src:h=C a*X^4+C b*X^2+C c)
 (thin:X^1∣b→¬X^3∣h.eval (C x)):
 ∃T:L[X],T.eval 0=x∧¬X^3∣h.eval T:=by
 by_cases bad:X^3∣h.eval (C x)
 case neg=>exact ⟨C x,eval_C,bad⟩
 refine ⟨C x+X,by simp,fun dvd=>thin ?_ bad⟩
 rw[walk51 src] at dvd
 have q:(X:L[X])^3∣b*X^2:=by
  have h4:(X:L[X])^3∣a*X^4:=dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide:3≤4)) _
  exact (dvd_add_right h4).mp ((dvd_add_right bad).mp dvd)
 rw[show (3:ℕ)=1+2 by decide,pow_add] at q
 exact (mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp q
theorem paintFour60 {x:L} {w d:ℕ} {z:ℝ}
  (v:Wall h B e P Q a)
  (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:quotaV h B e P Q a)
  (unit:∀i,(Q i).eval 0≠0) (lo:0< d) (he:13≤ e) (top:e≤15)
  (deep:Prop) (trial:Trial H 4 P Q p w) (wh:w=4∨w=2) (wd:1<d→w=4→deep)
  (paint:Paint P Q p H x d) (hz:z=zFlex60 e)
  (fd:f.natDegree≤5) (fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(a i)∣form f 5 (P i) (Q i))
  (peak:Prop) (test:d=1→¬peak→Trial f 5 P Q p 4∨Trial H 4 P Q p 3):
  scope60 h B e P Q a p 0≤tag60 e+debt60 e d peak deep:=by
 obtain ⟨v',eq,_⟩:=v.reduce fac
 have he':(13:ℝ)≤ e:=by exact_mod_cast he
 have nn:=tag60nn (e:=e) top
 have lower:(13:ℝ)-(e:ℝ)≤tag60 e:=le_max_left _ _
 rcases paint.classes v' with ⟨rfl,⟨u⟩|⟨⟨u⟩,s⟩⟩|⟨ne,⟨u⟩,s⟩
 ·have fee:=heavyQuote62 (D:=1) le_rfl lo (.inl ⟨rfl,rfl,by omega⟩) v fac pr fixed unit he top trial u.some fd fp pay peak test
  norm_num[debt60] at fee ⊢
  split_ifs at fee ⊢<;>linarith only[fee,nn]
 ·have fee:=heavyQuote62 (D:=1) le_rfl lo (.inl ⟨rfl,rfl,by omega⟩) v fac pr fixed unit he top trial u fd fp pay peak test
  norm_num[debt60] at fee ⊢
  split_ifs at fee ⊢<;>linarith only[fee,nn]
 ·have dl:(2:ℝ)≤d:=by exact_mod_cast show 2≤d by omega
  subst z
  rcases wh with rfl|rfl
  ·have l3:3≤d ∨ d=2:=by omega
   rcases l3 with l3|rfl
   ·have fee:=heavyQuote62 (D:=d) le_rfl lo (.inr ⟨rfl,.inr ⟨by omega,by omega⟩⟩) v fac pr fixed unit he top trial u fd fp pay peak test
    simp only[if_pos l3,ne,false_and,if_false] at fee
    norm_num[debt60,lo.ne',ne,wd (by omega) rfl]
    split_ifs at fee ⊢<;>linarith only[fee,nn,dl]
   have fee:=heavyQuote62 (D:=2) le_rfl lo (.inr ⟨rfl,.inr ⟨by decide,by decide⟩⟩) v fac pr fixed unit he top trial u fd fp pay peak test
   norm_num[debt60,wd (by omega) rfl] at fee ⊢
   linarith only[fee,nn]
  by_cases d2:d=2
  ·subst d
   have fee:=heavyQuote62 (D:=2) le_rfl lo (.inr ⟨rfl,.inl ⟨rfl,rfl⟩⟩) v fac pr fixed unit he top trial u fd fp pay peak test
   norm_num[debt60] at fee ⊢
   split_ifs at fee ⊢<;>linarith only[fee,nn]
  have dl3:3≤d:=by omega
  have fee:=heavyQuote62 (D:=d) le_rfl lo (.inr ⟨rfl,.inr ⟨by omega,by omega⟩⟩) v fac pr fixed unit he top trial u fd fp pay peak test
  simp only[if_pos dl3,ne,false_and,if_false] at fee
  norm_num[debt60,lo.ne',ne,d2] at fee ⊢
  have d3:(3:ℝ)≤d:=by exact_mod_cast dl3
  split_ifs at fee ⊢<;>linarith only[fee,nn,d3]
section
variable {h H B f:L[X][X]} {e:ℕ} {P Q:I→ L[X]} {a p:I→ℕ} {x:L}
variable [Infinite L] [Nonempty I]
/-- At a singly marked place, separate a primitive auxiliary polynomial from
    the case with a vertical factor. Removing one factor of X costs one
    interpolation condition but gives four units of resultant order. The
    degree-five test still supplies the full joint projection bound. -/
theorem oneMark65 {b:ℕ} (v:Wall h B e P Q a)
  (fac:h=C (X^1)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:quotaV h B e P Q a) (unit:∀i,(Q i).eval 0≠0) (lo:13≤e) (he:e≤15)
  (trial:Trial H 4 P Q p 2) (cl:Cluster P Q p b)
  (fd:f.natDegree≤5) (fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(a i)∣form f 5 (P i) (Q i)):
  scope60 h B e P Q a p 0≤(13:ℝ)-(e:ℝ):=by
 obtain ⟨v',eq,rc⟩:=v.reduce fac
 have pos (i:I):0<capW a p 0 1 i:=by unfold capW;omega
 have pm (i:I):p i≤capW a p 0 1 i:=by unfold capW capV;omega
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((shade a 1 i:ℝ)+1):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 unfold scope60
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,mul_zero,mul_one,one_mul]
 have d:=div_mul_cancel₀ (zFlex60 e) n
 by_cases bn:B.map (evalRingHom 0)≠0
 ·have bound0:Seal H B 4 e P Q (shade a 1) (fun i=>shade a 1 i+4):=by
   intro i
   let y:=(P i).eval 0/(Q i).eval 0
   obtain ⟨A,deg,pay⟩:=fixed y
   refine ⟨_,deg,by rw[add_sub_cancel_left,fac];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
    ?_,fun lt=>False.elim ((not_lt.mpr v'.hd.ge) lt),?_⟩
   ·simp[fac]
   intro j meet
   have act:(P j).eval 0=y*(Q j).eval 0:=by
    unfold y
    rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at meet
    rw[div_mul_eq_mul_div,meet,mul_div_cancel_left₀ _ (unit i)]
   apply dvd_trans _ (pay j act)
   apply pow_dvd_pow
   have:=eq j
   dsimp only
   omega
  have zf:=(hueWall (p:=p) (c:=4) v fac pr fixed unit (by decide) le_rfl).tangentPos
    (V:=4) (c:=0) pos pm trial (fun _=>by simp) (fun _=>⟨bn,bound0⟩)
    (etaFlex60 e) (zFlex60 e/Fintype.card I) (by unfold etaFlex60;split<;>norm_num)
  rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at zf
  rw[mul_add,show 6*(zFlex60 e/(Fintype.card I:ℝ))*(Fintype.card I:ℝ)=6*zFlex60 e by rw[mul_assoc,d]]
  rw[mul_add,show 6*(zFlex60 e/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*(((4:ℕ):ℝ)/3))=8*zFlex60 e by
    rw[←mul_assoc,mul_assoc 6,d];norm_num;ring] at zf
  interval_cases e<;>norm_num[zFlex60,etaFlex60] at zf ⊢<;>linarith only[zf]
 have dv:C X∣B:=by
  rw[C_dvd_iff_dvd_coeff]
  intro i
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,←coe_evalRingHom,←coeff_map,not_ne_iff.mp bn,coeff_zero]
 obtain ⟨B',be⟩:=dv
 have rn:=v'.rn
 rw[be,resultant_C_mul_right] at rn
 have rn':resultant H B' 4 e≠0:=by intro z;simp[z] at rn
 have rd:(resultant H B 4 e).rootMultiplicity 0=(resultant H B' 4 e).rootMultiplicity 0+4:=by
  rw[be,resultant_C_mul_right]
  simpa [mul_comm] using ord_add51 rn' 4
 have bd:B'.natDegree≤e:=by
  have b:=v.bd
  rwa [be,natDegree_C_mul X_ne_zero] at b
 have st:Inputs H B' 4 e P Q (shade a 1) (fun i=>shade a 1 i+3) (capW a p 0 1):=by
  refine ⟨v'.hd.le,v'.hn,bd,rn',Or.inl pr,v'.qn,v'.pq,v'.fn,v'.eq,?_,?_⟩
  ·intro i
   unfold capW capV
   have:=eq i
   omega
  intro i
  let y:=(P i).eval 0/(Q i).eval 0
  obtain ⟨A,deg,pay⟩:=fixed y
  have ea:B+h*A=C X*(B'+H*A):=by rw[be,fac,pow_one];ring
  rw[ea,natDegree_C_mul X_ne_zero] at deg
  refine ⟨_,deg,by rw[add_sub_cancel_left];exact dvd_mul_right _ _,
   fun lt=>False.elim ((not_lt.mpr v'.hd.ge) lt),?_⟩
  intro j meet
  have act:(P j).eval 0=y*(Q j).eval 0:=by
   unfold y
   rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at meet
   rw[div_mul_eq_mul_div,meet,mul_div_cancel_left₀ _ (unit i)]
  have u:=pay j act
  rw[ea,form_Cmul51,pow_succ',mul_dvd_mul_iff_left X_ne_zero] at u
  apply dvd_trans _ u
  apply pow_dvd_pow
  have:=eq j
  dsimp only
  omega
 obtain ⟨R,T,Ht,U,hu,hz,_,_,_,hr,_,_,paid⟩:=
   st.fifthPos60 (D:=1) (extra:=0) pos pm trial (fun _=>rfl)
     fd fp (fun i=>by simpa only [eq i] using pay i)
     cl (etaFlex60 e) (by unfold etaFlex60;split<;>norm_num)
 have zf:=paid (zFlex60 e/Fintype.card I) 1
 rw[rd,Nat.cast_add]
 rw[mul_add,show 6*(zFlex60 e/(Fintype.card I:ℝ))*(Fintype.card I:ℝ)=6*zFlex60 e by rw[mul_assoc,d]]
 norm_num at hu hr
 interval_cases e<;>norm_num[zFlex60,etaFlex60] at zf ⊢<;>linarith only[zf,hu,hz,hr]
variable {w d:ℕ} {z:ℝ}
theorem paintThree60 {x:L}
  (v:Wall h B e P Q a)
  (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:quotaV h B e P Q a)
  (unit:∀i,(Q i).eval 0≠0) (lo:0< d) (he:13≤ e)
  (trial:Trial H 4 P Q p w) (ww:w+d=3)
  (paint:Paint P Q p H x d) (hz:z=zFlex60 e) (top:e≤15)
  (fd:f.natDegree≤5) (fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(a i)∣form f 5 (P i) (Q i)):
  scope60 h B e P Q a p 0≤tag60 e:=by
 obtain ⟨v',eq,_⟩:=v.reduce fac
 have he':(13:ℝ)≤ e:=by exact_mod_cast he
 apply le_trans _ (show (13:ℝ)-(e:ℝ)≤tag60 e from le_max_left _ _)
 rcases paint.classes v' with ⟨rfl,⟨u⟩|⟨⟨u⟩,s⟩⟩|⟨ne,⟨u⟩,s⟩
 ·obtain rfl: w=2:=by omega
  exact oneMark65 v fac pr fixed unit he top trial u.some fd fp pay
 ·obtain rfl: w=2:=by omega
  exact oneMark65 v fac pr fixed unit he top trial u fd fp pay
 ·refine (hueScope60 (c:=7) v fac pr fixed unit lo (by omega) trial u _ (22/5) z hz rfl
    (by unfold etaFlex60;split<;>norm_num) (Or.inr fun i h=>by rw[s] at h;omega)).trans ?_
  rcases show d=2∨d=3 by omega with rfl|rfl<;>subst z
  all_goals first
   | rw[show w=1 by omega];interval_cases e<;>norm_num[zFlex60,etaFlex60]
   | rw[show w=0 by omega];interval_cases e<;>norm_num[zFlex60,etaFlex60]
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
variable {I:Type} {h H B:L[X][X]} {e d:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w c u b g:ℕ} {z:ℝ} {x:L}
/-- The same projected mass has total contact at most four at the
    marked point and marked unit mass at most five sixths.  At order
    one of the denominator the degree of B bounds the unmarked mass. -/
theorem thinOne67 [Infinite L] [Fintype I] [Nonempty I]
 (r:Repair h B e P Q a p 4 (2*1) 0 0) (he:e=14) (fan:fan54 P Q p 5):
 scope60 h B e P Q a p 1≤18:=by
 subst e
 let M:=capW a p 1 1
 have cap (i:I):3*a i+2*1+0*p i≤M i:=by unfold M capW capV;omega
 have pm (i:I):2*p i≤M i:=by unfold M capW capV;omega
 have data:Inputs h B 4 14 P Q a (fun i=>a i+2) M:=by
  have eq:demand a p (2*1) 0=(fun i=>a i+2):=by
   funext i
   simp [demand]
  simpa only [eq,pow_zero,map_one,one_mul,mul_one] using r.inputs cap
 have cov:lowCover60 p (5/6) (kernel P Q M):=by
  intro η
  have h0:=cover54 r.trial r.pq pm fan (.inr (.inl rfl)) η
  norm_num at h0 ⊢
  exact h0
 obtain ⟨R,T,H,U,_,tn,_,_,ar,aw,ut,uo,vol,bill⟩:=data.lowDual60
  (fun i=>by have:=cap i;omega) r.trial (V:=2) (fun _=>rfl) (.inr rfl)
  (le_refl 2) r.bdeg (r.extra (by decide)).2 (fun i=>by simpa using r.raw i)
  (etaFlex60 14) (5/6) (by norm_num[etaFlex60]) cov
 have q:=bill (zFlex60 14/Fintype.card I) 2
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 rw[div_mul_cancel₀ _ n] at q
 unfold scope60
 norm_num [zFlex60,etaFlex60,recovery60,M] at q aw vol ⊢
 linarith only [ar,aw,ut,uo,vol,q,tn]

theorem thin60 [Infinite L] [Fintype I] [Nonempty I] (r:Repair h B e P Q a p 4 (2*g) 0 0)
 (lo:13≤e) (he:e≤15) (le:g≤1) (fan:fan54 P Q p 5):
 scope60 h B e P Q a p g≤(if e=13 then 89/5 else 18):=by
 by_cases critical:e=14∧g=1
 ·obtain ⟨rfl,rfl⟩:=critical
  exact thinOne67 r rfl fan
 have cap (i:I):3*a i+2*g+0*p i≤capW a p g 1 i:=by unfold capW capV;omega
 have pm (i:I):2*p i≤capW a p g 1 i:=by unfold capW capV;omega
 have v:=r.tariff54 cap pm fan (.inr (.inl rfl)) (W:=4) (.inl (by norm_num))
   (etaFlex60 e) (zFlex60 e/Fintype.card I) (by unfold etaFlex60;split<;>norm_num)
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at v
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have k:=div_mul_cancel₀ (zFlex60 e) n
 unfold scope60
 rcases show g=0∨g=1 by omega with rfl|rfl
 ·interval_cases e<;>first | exact (critical ⟨rfl,rfl⟩).elim | (norm_num[zFlex60,etaFlex60,recovery60] at v ⊢<;>linarith only[v])
 rw[mul_add,show 6*(zFlex60 e/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*(((2*1:ℕ):ℝ)/3))=4*zFlex60 e by
   rw[←mul_assoc,mul_assoc 6,k];norm_num;ring] at v
 interval_cases e<;>first | exact (critical ⟨rfl,rfl⟩).elim | (norm_num[zFlex60,etaFlex60,recovery60] at v ⊢<;>linarith only[v])
namespace Bench
variable (v:Bench h B e P Q a p x g)
include v
theorem four60 [Infinite L] [Fintype I] [Nonempty I]
  (he:e≤15) (vg:0<d→0<g)
  (pr:g=0→ h.map (evalRingHom 0)≠0)
  (fac:h=C (X^d)*H)
  (src:∃T:L[X],T.eval 0=x∧¬X^5∣H.eval T)
  (pay:1< g∨0< d→ PatchFee h B e P Q a x (2*g) 1 0):
  ∀peak deep:Prop,(d=0→fan54 P Q p 5)→scope60 h B e P Q a p g≤ debt60 e d peak deep:=by
 intro peak deep fan
 obtain ⟨T,eq,no⟩:=src
 have tr:Trial h 4 P Q p (4+d):=by
  apply makeTrial v.hd v.hit
  refine ⟨T,eq,?_⟩
  rwa [fac,eval_mul,eval_C,show 4+d+1=d+5 by omega,pow_add,
     mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
 by_cases hg:1< g∨0< d
 ·have hi:14≤debt60 e d peak deep:=by
   have n:=Nat.cast_nonneg (α:=ℝ) d
   unfold debt60
   split_ifs<;>first | norm_num;done
                        | linarith only[show (2:ℝ)≤d by exact_mod_cast (by omega:2≤d)]
  exact thick60 (v.repair pr tr (fun _=>rfl) (fun _=>pay hg)) (by omega) v.room he
   (by linarith only[hi]) (.inr (.inr hi))
 have z0:d=0:=by omega
 subst d
 rw[show debt60 e 0 peak deep=(if e=13 then 89/5 else 18) by simp[debt60]]
 exact thin60 (v.repair pr tr (fun _=>rfl) (by omega)) v.room he (by omega) (fan rfl)
theorem settle60 [Infinite L] [Fintype I] [Nonempty I]
  (he:e≤15)
  (fac:h=C (X^d)*H)
  (pr:H.map (evalRingHom 0)≠0)
  (paint:0< d→ Nonempty (Paint P Q p H x d))
  {f:L[X][X]} (fd:f.natDegree≤5) (fp:0<d→f.map (evalRingHom 0)≠0)
  (fpay:0<d→∀i,X^(a i)∣form f 5 (P i) (Q i))
  (peak:Prop) (test:d=1→¬peak→Trial f 5 P Q p 4∨Trial H 4 P Q p 3)
  (alt:0< d→ g=0→ quotaV h B e P Q a)
  (top:1< g∨0< d→ PatchFee h B e P Q a x (2*g) 1 0)
  {A₄ A₂ A₀:L[X]} (src:h=C A₄*X^4+C A₂*X^2+C A₀)
  (fan:X^2∣A₂∧X^4∣h.eval (C x)→d=0→fan54 P Q p 5)
  (reg:(X^2∣A₂→¬X^4∣h.eval (C x))→
    let u:ℕ:=if 2*g=0 then 1 else 0
    PatchFee h B e P Q a x (2*g) (u+1) u):
  scope60 h B e P Q a p g≤
   (if 0< d then tag60 e else 0)+(if X^2∣A₂∧X^4∣h.eval (C x) then
     debt60 e d peak (X^(d+1)∣A₂∧X^(d+3)∣h.eval (C x)) else 0):=by
 have nn:0≤(if 0< d then tag60 e else 0):=by split;exact tag60nn he;exact le_rfl
 obtain ⟨red,eq,rc⟩:=v.toWall.reduce fac
 by_cases iv:0< d∧g=0
 ·rcases iv with ⟨lo,rfl⟩
  rw[if_pos lo]
  split_ifs with m
  ·let deep:Prop:=X^(d+1)∣A₂∧X^(d+3)∣h.eval (C x)
   have app:=paintFour60 (f:=f) (w:=4) (p:=p) (z:=zFlex60 e) (x:=x) v.toWall fac pr (alt lo rfl) (fun i=>((paint lo).some.pt i).2.1) lo v.room he deep
   have hs:=split51 src fac
   by_cases dd:deep
   ·exact app (makeTrial red.hd v.hit (slope4 hs pr x)) (.inl rfl) (fun _ _=>dd) (paint lo).some rfl fd (fp lo) (fpay lo) peak test
   have no:X^1∣H.coeff 2→¬X^3∣H.eval (C x):=by
    intro y z
    apply dd
    constructor
    ·have eq:X^d*H.coeff 2=A₂:=by
      rw[←coeff_C_mul,←fac,src]
      simp[coeff_C_mul,coeff_X_pow]
     rw[pow_add,←eq]
     exact mul_dvd_mul dvd_rfl y
    rw[pow_add,fac,eval_mul,eval_C]
    exact mul_dvd_mul dvd_rfl z
   exact paintFour60 v.toWall fac pr (alt lo rfl) (fun i=>((paint lo).some.pt i).2.1) lo v.room he deep
    (makeTrial red.hd v.hit (slopeTwo63 hs no)) (.inr rfl) (by omega) (paint lo).some rfl fd (fp lo) (fpay lo) peak test
  rw[add_zero]
  obtain ⟨T,eq,no⟩:=slope3 (x:=x) src (fun l h=>m ⟨l,h⟩)
  rw[fac,eval_mul,eval_C] at no
  have le:d≤3:=by
   by_contra! h
   exact no (dvd_mul_of_dvd_left (pow_dvd_pow _ h) _)
  refine paintThree60 v.toWall fac pr (alt lo rfl) (fun i=>((paint lo).some.pt i).2.1) lo v.room
    (makeTrial (w:=3-d) red.hd v.hit ⟨T,eq,?_⟩) (by omega) (paint lo).some rfl he fd (fp lo) (fpay lo)
  rwa [show (4:ℕ)=d+(3-d+1) by omega,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at no
 have p0:g=0→ h.map (evalRingHom 0)≠0:=by
   intro e
   simpa only [fac,show d=0 by omega,pow_zero,map_one,one_mul] using pr
 by_cases m:X^2∣A₂∧X^4∣h.eval (C x)
 ·rw[if_pos m]
  exact (v.four60 he (by omega) p0 fac (slope4 (split51 src fac) pr x) top peak _ (fan m)).trans
   (le_add_of_nonneg_left nn)
 rw[if_neg m,add_zero]
 have h3:X^2∣A₂→¬X^4∣h.eval (C x):=fun l h=>m ⟨l,h⟩
 refine le_trans (regular60 (v.repair (u:=if 2*g=0 then 1 else 0)
  (c:=(if 2*g=0 then 1 else 0)+1) p0 (makeTrial v.hd v.hit (slope3 src h3))
  ?_ (fun _=>reg h3)) ?_ v.room he) nn
 all_goals split_ifs<;>intros<;>omega
end Bench
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
include N in
theorem Bench.quote60 [Infinite L] {I:Type} [Fintype I] [Nonempty I]
  {h H f B:L[X][X]} {e d₀ g:ℕ} {P Q:I→ L[X]}
  {a p:I→ℕ} {x:L} (v:Bench h B e P Q a p x g)
  (he:e≤15)
  (fac:h=C (X^d₀)*H) (pr:H.map (evalRingHom 0)≠0)
  (paint:0< d₀→ Nonempty (Paint P Q p H x d₀))
  {A₄ A₂ A₀ r:L[X]}
  (src:h=C A₄*X^4+C A₂*X^2+C A₀)
  (b0:X∣A₂) (h0:X∣h.eval (C x))
  (fd:f.natDegree≤5) (fp:0<d₀→f.map (evalRingHom 0)≠0) (rk:X^(2*g)∣r)
  (y:I→ FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (peak:Prop) (test:¬peak→¬B6407Prefix.OrdinaryOrder (f.comp (C (C x)+X)) 5 ∨
    ¬B6407Prefix.OrdinaryOrder (h.comp (C (C x)+X)) 5)
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i))):
  scope60 h B e P Q a p g≤
   (if 0< d₀ then tag60 e else 0)+(if X^2∣A₂∧X^4∣h.eval (C x) then
      debt60 e d₀ peak (X^(d₀+1)∣A₂∧X^(d₀+3)∣h.eval (C x)) else 0):=by
 have kh(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
  rw[v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)
 have div(l:0< d₀):C X∣h:=by
  rw[fac,map_pow]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ l.ne') _
 have sharp:d₀=1→¬peak→Trial f 5 P Q p 4∨Trial H 4 P Q p 3:=by
  intro d1 np
  obtain ⟨red,_,_⟩:=v.toWall.reduce fac
  apply exactTrial64 fd red.hd v.hit _ (test np)
  rwa [←d1]
 refine v.settle60 he fac pr paint fd fp ?_ peak sharp ?_ ?_ src ?_ ?_
 ·intro hd i
  have qe:=((paint hd).some.pt i).2.1
  have yf:high 0 (y i):=divreg qe (by rw[ye i];exact high.basic _)
  apply formPay (v.qn i) (ye i) fd
  rw[slo i]
  have paid:=valForm (h:=h) (k:=a i) qe (v.qn i) (ye i) v.hd.le (kh i)
  have pp:=paid.mul (regular12 N yf).1
  exact pp
 ·intro l zero α
  obtain ⟨A,_,deg,pay⟩:=verticalFix N α P Q a v.hd.le fd v.bd v.room v.qn v.pq
   y ye slo recov (div l) rk kh
  exact ⟨A,deg,by simpa only [zero,mul_zero,add_zero] using pay⟩
 ·intro h
  simp only[PatchFee,pow_zero,map_one,one_mul]
  by_cases l:0< d₀
  ·exact verticalFix N x P Q a v.hd.le fd v.bd v.room v.qn v.pq
    y ye slo recov (div l) rk kh
  exact thickFix N x P Q a v.hd.le fd v.bd v.room v.qn v.pq
   y ye slo recov (by omega) rk kh
 ·intro m h0
  have ph:h.map (evalRingHom 0)≠0:=by simpa only [fac,h0,pow_zero,map_one,one_mul] using pr
  exact slopeFan54 N src m.1 m.2 ph fd v.hd.le v.pq ye slo v.hit
 ·intro m
  exact regularFix N x P Q a v.hd.le fd v.bd v.room v.qn v.pq
   y ye slo recov src b0 h0 m rk kh (by omega)
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
set_option maxHeartbeats 1800000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
theorem fanMass60 {I:Type} [Fintype I] {D:I→I→ℝ} {p:I→ℕ} {r:I→ℝ} {A:ℝ}
 (dn:∀i j,0≤D i j) (pp:∀i,p i=0∨p i=1) (rn:∀i,0≤r i)
 (hb:∀i,p i=1→potential D r i≤A) (ap:0<A)
 (cov:∀η:ℝ,∀u:I→ℝ,0≤η^2*(5/6)+2*η*(∑i,u i*p i)+∑i,u i*(∑j,D i j*u j)):
 ∑i,r i*p i≤5/6*A:=by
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
namespace Inputs
variable {I:Type} [Fintype I] {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w V c:ℕ}
theorem fanPos60 [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,2*p i≤ M i) (sh:fan54 P Q p 5) {K:ℕ} (kp:0<K) (bd:∀i,p i=1→a i≤K) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(5/6)+((c:ℝ)-6*η)*(5/6*((K:ℝ)+V/3))
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain ⟨m,_⟩:=measure_zero_exists L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤ R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)+V/3=m.val h.z+V/3 +
   ∑j,(Point.paths m).d (v.tag m pos i) (h.points R rp j):=by
  rw[v.exacts m pos h rp mr i]
  change _=_ + ∑j,(v.tag m pos i).depth (h.points R rp j)
  ring
 have vn:0≤(V:ℝ)/3:=by positivity
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ)+V/3)
  (h.points R rp) (m.val h.z+V/3)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  (add_nonneg h.nn vn) ex (v.chargeRoot m pos h r rp mr)
  (by
   intro up
   by_cases vh:0< V
   ·exact v.chargeExtra m pos (vert vh).2 rp mr (vert vh).1
   have vv:V=0:=Nat.eq_zero_of_not_pos vh
   exact v.chargeVert m pos h rp mr (by simpa [vv] using up))
 have cov0:=cover54 trial v.pq pm sh (.inr (.inl rfl))
 norm_num at cov0
 have cov:=cov0 η
 have pp (i:I):p i=0∨p i=1:=by
  rcases trial with z|⟨_,_,_,z⟩
  ·exact .inl (z _)
  rw[z];split <;>simp
 have db:∑i,l i*(p i:ℝ)≤5/6*((K:ℝ)+(V:ℝ)/3):=by
  rw[eq] at cov0
  exact fanMass60 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
    (fun _ _=>(Point.paths m).nn _ _) pp ln (by
     intro i hp
     exact (lv i).le.trans (add_le_add_left (by exact_mod_cast bd i hp) _)) (by positivity) cov0
 rw[eq] at cov ⊢
 refine tangent54 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ _ db ?_ le cov
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
 ·have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  linarith only[eq]
theorem fanZero66 [Infinite L] (v:Inputs g B d e P Q a k M)
  (pm:∀i,2*p i≤ M i) (sh:fan54 P Q p 5) (bd:∀i,p i=1→a i≤2) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(5/6)+((c:ℝ)-6*η)*(5/6*(2+V/3))
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0< M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬r i):(a i:ℝ)+V/3=0:=by
  have hc:=v.cap i
  rw[ks,zero i hi] at hc
  simp[show a i=0 by omega,show V=0 by omega]
 have sp (i:I) (hi:¬r i):(p i:ℝ)=0:=by
  have hc:=pm i;rw[zero i hi] at hc
  simp[show p i=0 by omega]
 have sn (i:I) (hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j hj=>by simp[kernel,zero j hj])
 rw[trim r _ sm,trim r _ sp,trim r _ sn]
 simp only[se]
 exact (v.restrict r).fanPos60 (fun i=>i.property) (fun i=>pm i) (sh.restrict r) (K:=2) (by decide) (fun i=>bd i) (trial.restrict r)
  (fun i=>ks i) (fun h=>⟨(vert h).1,(vert h).2.restrict r⟩) η z le
end Inputs
namespace Repair
variable {I:Type} {h B:L[X][X]} {e:ℕ} {P Q:I→ L[X]} {a p k M:I→ℕ} {w V c u:ℕ}
variable (r:Repair h B e P Q a p w V c u)
include r
theorem tariff60 [Fintype I] [Infinite L] (cap:∀i,3*a i+V+c*p i≤ M i) (pm:∀i,2*p i≤ M i) (sh:fan54 P Q p 5) (bd:∀i,p i=1→a i≤4) (pos:∀i,0<M i)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(5/6)+((c:ℝ)-6*η)*(5/6*(4+V/3))
  ≤ ((resultant h B 4 e).rootMultiplicity 0:ℝ)+4*u+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 have v:=r.inputs cap
 have fr (hv:0< V):(C (X^u)*B).map (evalRingHom 0)≠0 ∧
   Seal h (C (X^u)*B) 4 e P Q a (demand a p V c):=by
  obtain ⟨eq,bn⟩:=r.extra hv
  refine ⟨by simpa [eq] using bn,?_⟩
  intro i
  obtain ⟨A,ad,dv,se,hits⟩:=r.patched i
  exact ⟨A,ad,dv,se hv,fun lt=>False.elim ((not_lt.mpr r.hdeg.ge) lt),hits⟩
 have pay:=v.fanPos60 pos pm sh (K:=4) (by decide) bd r.trial (c:=c) (V:=V) (fun i=>rfl) fr η z le
 have ct:(resultant h (C (X^u)*B) 4 e).rootMultiplicity 0=
   (resultant h B 4 e).rootMultiplicity 0+4*u:=by
  rw[resultant_C_mul_right,←pow_mul,mul_comm (X^(u*4))]
  simpa [mul_comm u 4] using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=u*4) r.rn
 rw[ct] at pay
 push_cast at pay
 exact pay
end Repair
variable {I:Type} {h H B:L[X][X]} {e d:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w c u b g:ℕ} {z:ℝ} {x:L}
theorem discount60 [Infinite L] [Fintype I] [Nonempty I] (r:Repair h B e P Q a p 4 (2*g) 0 0)
 (bd:∀i,p i=1→a i≤4) (lo:13≤e) (he:e≤15) (le:g≤1) (fan:fan54 P Q p 5):
 scope60 h B e P Q a p g≤6:=by
 have cap (i:I):3*a i+2*g+0*p i≤capW a p g 1 i:=by unfold capW capV;omega
 have pm (i:I):2*p i≤capW a p g 1 i:=by unfold capW capV;omega
 have v:=r.tariff60 cap pm fan bd (by intro i;unfold capW;omega)
   (etaFlex60 e) (zFlex60 e/Fintype.card I) (by unfold etaFlex60;split<;>norm_num)
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at v
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have k:=div_mul_cancel₀ (zFlex60 e) n
 unfold scope60
 rcases show g=0∨g=1 by omega with rfl|rfl
 ·interval_cases e<;>norm_num[zFlex60,etaFlex60,recovery60] at v ⊢<;>linarith only[v]
 rw[mul_add,show 6*(zFlex60 e/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*(((2*1:ℕ):ℝ)/3))=4*zFlex60 e by
   rw[←mul_assoc,mul_assoc 6,k];norm_num;ring] at v
 interval_cases e<;>norm_num[zFlex60,etaFlex60,recovery60] at v ⊢<;>linarith only[v]
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end UnitFlexFan60

section UnitFlexLowBound60
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5400
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove B6401KerDOrders B6407Prefix
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f:BiPoly L} {x:L} {a b c:L[X]}
private theorem fanTermLow66
  (src:h=C a*X^4+C b*X^2+C c)
  (cc:X^2∣h.eval (C x)) (small:¬(X∣b∧X^3∣h.eval (C x)))
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (fd:f.natDegree≤5) (hd:h.natDegree≤4):
  ∃G:BiPoly L,G.natDegree≤5∧(∃k,¬X^3∣G.coeff k) ∧
    (∀i:ℕ,3< i→X^3∣G.coeff i)∧
    G=(f.comp (C (C x)+X)).comp (C X*X)+X*(h.comp (C (C x)+X)).comp (C X*X)∧∀v y:E,y=φ (C x)+φ X*v→V(v) G=V(y) f+v*V(y) h:=by
 let R:=C (C x)+(X:BiPoly L)
 let F:=f.comp R
 let H:=h.comp R
 have hh:H=C a*X^4+C b*X^2+C (h.eval (C x)):=by
  unfold H R
  rw[src,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
   show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  simp only[eval_add,eval_C,eval_mul,eval_pow,eval_X,map_add,map_mul,map_pow]
  ring
 have deg(g:BiPoly L):(blow (g.comp R)).natDegree≤g.natDegree:=by
  change ((g.comp R).comp (C X*X)).natDegree≤_
  have small:R.natDegree≤1:=(natDegree_add_le _ _).trans (by simp)
  rw[natDegree_comp,natDegree_C_mul X_ne_zero,natDegree_X,mul_one,natDegree_comp]
  exact (Nat.mul_le_mul_left _ small).trans_eq (mul_one _)
 refine ⟨blow F+X*blow H,(natDegree_add_le _ _).trans (max_le ((deg f).trans fd)
   (natDegree_mul_le.trans ?_)),?_,?_,rfl,?_⟩
 ·rw[natDegree_X];have h':(blow H).natDegree≤4:=(deg h).trans hd
  omega
 ·by_cases bb:X∣b
  ·refine ⟨1,?_⟩
   have hc:H.coeff 0=h.eval (C x):=by rw[hh];simp[coeff_C_mul,coeff_X_pow,coeff_C]
   have hef:F.coeff 1=(H.coeff 0).derivative:=fe
   rw[coeff_add,show (1:ℕ)=0+1 from rfl,coeff_X_mul,blow_coeff,blow_coeff,hef,hc,
    pow_zero,pow_one,one_mul]
   intro z
   apply small
   refine ⟨bb,?_⟩
   rw[X_pow_dvd_iff]
   intro k hk
   have a:=X_pow_dvd_iff.mp z k hk
   interval_cases k
   ·simpa using a
   ·exact X_pow_dvd_iff.mp cc _ (by decide)
   ·simpa [coeff_X_mul,coeff_derivative,CharTwo.add_self_eq_zero] using a
  refine ⟨3,?_⟩
  have hc:H.coeff 2=b:=by rw[hh];simp[coeff_C_mul,coeff_X_pow,coeff_C]
  rw[coeff_add,show (3:ℕ)=2+1 from rfl,coeff_X_mul,blow_coeff,blow_coeff,hc]
  intro z
  have d:=(dvd_add_right (dvd_mul_right _ _)).mp z
  rw[pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at d
  exact bb d
 ·intro i hi
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
  rw[coeff_add,coeff_X_mul,blow_coeff,blow_coeff]
  exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
 intro v y e
 change eval₂ φ v (F.comp (C X*X)+X*H.comp (C X*X))=_
 unfold F H R
 simp only[eval₂_comp,eval₂_mul,eval₂_add,eval₂_C,eval₂_X,←e,coe_eval₂RingHom]
private theorem fanRootLow66 {G T:BiPoly L} {j:ℕ} {Q R:L[X]} {v:E}
  (pr:T.map (evalRingHom 0)≠0) (td:T.natDegree≤5)
  (je:G=C (X^j)*T) (jl:j<3) (qn:Q.eval 0≠0)
  (ve:φ Q*v=φ R) (hv:high 3 (V(v) G)):
  R.eval 0/Q.eval 0∈(T.map (evalRingHom 0)).roots.toFinset:=by
 have dv:X^3∣X^j*form T 5 R Q:=by
  apply unpoly
  have eq:φ (X^j*form T 5 R Q)=φ Q^5*V(v) G:=by
   rw[map_mul,frmRat T 5 td (by intro z;apply qn;rw[z,eval_zero]) ve,je,map_mul]
   rw[show V(v) (C (X^j))=φ (X^j) from eval₂_C _ _]
   exact mul_left_comm _ _ _
  rw[eq]
  have a:=((high.basic Q).pow 5).mul hv
  simpa only [zero_mul,mul_zero,zero_add] using a
 have w: X^j*X∣X^j*form T 5 R Q:=by
  rw[←pow_succ];exact (pow_dvd_pow _ jl).trans dv
 have zm:=(mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp w
 rw[X_dvd_iff,coeff_zero_eq_eval_zero,←coe_evalRingHom,form_map,coe_evalRingHom,
    form_eval _ _ _ _ qn (natDegree_map_le.trans td)] at zm
 exact Multiset.mem_toFinset.mpr ((mem_roots pr).mpr ((mul_eq_zero.mp zm).resolve_left (pow_ne_zero _ qn)))
include N in
private theorem fanHighLow66 {v y:E}
  (src:h=C a*X^4+C b*X^2+C c) (cc:X^2∣h.eval (C x))
  (yv:y=φ (C x)+φ X*v) (hv:high 0 v) (slo:V(y) f=V(y) h*d.d1 y):
  high 3 (V(y) f+v*V(y) h):=by
 have hX:high 1 (φ X):=by simpa only [pow_one] using (high.axis (K:=L) 1)
 have he:high 2 (V(y) h):=by
  have hi:=high.mul hX hv
  rw[Nat.add_zero,←show y-φ (C x)=φ X*v by rw[yv,add_sub_cancel_left]] at hi
  apply high.chartOrder (P:=C x) (k:=1) _ hi
  have hb:OrdinaryOrder (h.comp (C (C x)+X)) 2:=by
   rw[src,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
    show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
   intro i j ij
   have jl:j≤1:=by omega
   interval_cases j<;>simp[coeff_C_mul,coeff_X_pow,coeff_C]
   have e:=X_pow_dvd_iff.mp cc i (by omega)
   simpa [src,coeff_zero_eq_eval_zero] using e
   have cp (n:ℕ):((C (C x):BiPoly L)^n).coeff 1=0:=by rw[←map_pow,coeff_C];rfl
   rw[cp,cp];simp
  have r:=blow_divisible _ _ hb
  change C (X:L[X])^2∣(h.comp (C (C x)+X)).comp (C X*X) at r
  rw[comp_assoc,add_comp,C_comp,X_comp,←map_pow] at r
  rw[order,chartApply,pow_one]
  exact r
 have dy:d.d1 y=φ X*d.d1 v+v:=by
  rw[yv,map_add,d.m1,N.map1,N.map1,hasseDeriv_one,derivative_C,derivative_X,map_zero,map_one,one_mul,zero_add]
 rw[slo,dy,mul_add,add_assoc,mul_comm v,CharTwo.add_self_eq_zero,add_zero]
 have der:high 0 (d.d1 v):=(regular12 N hv).1
 have ra:=high.mul he (high.mul hX der)
 norm_num only [Nat.add_zero,show (2:ℕ)+1=3 from rfl] at ra
 exact ra
private theorem degreeDrop66 {L:Type} [Field L] {p:L[X]} (nz:p≠0)
  (deg:p.natDegree≤3) (v:L) (hv:v∈p.roots.toFinset) (dz:p.derivative.eval v=0):
  p.roots.toFinset.card≤2:=by
 have vr:IsRoot p v:=(mem_roots nz).mp (Multiset.mem_toFinset.mp hv)
 obtain ⟨q,hq⟩:=dvd_iff_isRoot.mpr vr
 have qn:q≠0:=by intro e;apply nz;rw[hq,e,mul_zero]
 have qv:q.eval v=0:=by
  rw[hq,derivative_mul,derivative_sub,derivative_X,derivative_C] at dz
  simpa using dz
 have sub:p.roots.toFinset⊆q.roots.toFinset:=by
  intro z zh
  have ze:=((mem_roots nz).mp (Multiset.mem_toFinset.mp zh))
  change p.eval z=0 at ze
  rw[hq,eval_mul,eval_sub,eval_X,eval_C,mul_eq_zero,sub_eq_zero] at ze
  exact Multiset.mem_toFinset.mpr ((mem_roots qn).mpr (ze.elim (fun t=>t.symm ▸ qv) id))
 have qd:q.natDegree≤2:=by
  rw[hq,natDegree_mul (X_sub_C_ne_zero _) qn,natDegree_X_sub_C] at deg
  omega
 exact (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans qd))

private theorem derivativeHigh66 {v y:E}
 (src:h=C a*X^4+C b*X^2+C c) (cc:X^2∣h.eval (C x))
 (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
 (yv:y=φ (C x)+φ X*v) (hv:high 0 v)
 (he:high 3 (V(y) h)):
 high 3 (V(v) (derivative ((f.comp (C (C x)+X)).comp (C X*X)+
    X*(h.comp (C (C x)+X)).comp (C X*X)))):=by
 have hX:high 1 (φ X):=by simpa only [pow_one] using (high.axis (K:=L) 1)
 have hy:h.derivative=0:=by
  rw[src,derivative_add,derivative_add,derivative_mul,derivative_mul,derivative_C,derivative_C,
    derivative_C,show (4:ℕ)=2*2 from rfl,pow_mul]
  have dy(p:BiPoly L):derivative (p^2)=0:=by rw[pow_two,derivative_mul,mul_comm p,CharTwo.add_self_eq_zero]
  simp only[dy,mul_zero,zero_mul,add_zero]
 have fh:high 2 (V(y) f.derivative):=by
  have hi:=high.mul hX hv
  rw[Nat.add_zero,←show y-φ (C x)=φ X*v by rw[yv,add_sub_cancel_left]] at hi
  apply high.chartOrder (P:=C x) (k:=1) _ hi
  have hb:OrdinaryOrder (f.derivative.comp (C (C x)+X)) 2:=by
   have co:(h.comp (C (C x)+X)).coeff 0=h.eval (C x):=by
    rw[coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero]
   have eq:derivative (f.comp (C (C x)+X))=f.derivative.comp (C (C x)+X):=by
    rw[derivative_comp,derivative_add,derivative_C,derivative_X,zero_add,one_mul]
   rw[←eq]
   intro i j ij
   rcases show j=0∨j=1 by omega with rfl|rfl
   ·rw[coeff_derivative,show (0:ℕ)+1=1 by decide,fe,co]
    norm_num
    rw[coeff_derivative]
    rcases show i=0∨i=1 by omega with rfl|rfl
    ·rw[X_pow_dvd_iff.mp cc 1 (by decide),zero_mul]
    ·norm_num;right;rw[← one_add_one_eq_two];exact CharTwo.add_self_eq_zero _
   ·rw[coeff_derivative]
    norm_num;right;rw[← one_add_one_eq_two];exact CharTwo.add_self_eq_zero _
  have r:=blow_divisible _ _ hb
  change C (X:L[X])^2∣(f.derivative.comp (C (C x)+X)).comp (C X*X) at r
  rw[comp_assoc,add_comp,C_comp,X_comp,←map_pow] at r
  rw[order,chartApply,pow_one]
  exact r
 have hs:high 3 (φ X*V(y) f.derivative+V(y) h):=(hX.mul fh).add he
 simpa only [derivative_add,derivative_mul,derivative_comp,derivative_C,derivative_X,hy,
   zero_mul,one_mul,zero_add,add_zero,mul_zero,zero_comp,comp_zero,coe_eval₂RingHom,
   eval₂_add,eval₂_mul,eval₂_C,eval₂_X,eval₂_one,mul_one,eval₂_comp,yv] using hs

include N in
theorem slopeFanLow66 {I:Type} {P Q:I→ L[X]} {p:I→ℕ} {y:I→ E}
  (src:h=C a*X^4+C b*X^2+C c) (cc:X^2∣h.eval (C x))
  (small:¬(X∣b∧X^3∣h.eval (C x)))
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (fd:f.natDegree≤5) (hd:h.natDegree≤4)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
  (tall:∃i,p i=1∧high 3 (V(y i) h)):
  fan54 P Q p 2:=by
 obtain ⟨G,gd,⟨k,gg⟩,ge⟩:=fanTermLow66 src cc small fe fd hd
 have gn:G≠0:=fun z=>gg (by rw[z,coeff_zero];exact dvd_zero _)
 obtain ⟨j,T,fac,tn⟩:=primitiveFactor gn
 have td:T.natDegree≤5:=by rw[fac,natDegree_C_mul (pow_ne_zero _ X_ne_zero)] at gd;exact gd
 have jl:j<3:=by
  by_contra! bad
  apply gg
  rw[fac,coeff_C_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ bad) _
 have dec (i:I):∃R:L[X],p i=1→(Q i).eval 0≠0∧P i=C x*Q i+X*R:=by
  by_cases ip:p i=1
  case neg=>exact ⟨0,fun u=>False.elim (ip u)⟩
  have e:(P i).eval 0=x*(Q i).eval 0:=by by_contra ne;simp[hit,ne] at ip
  have qn:(Q i).eval 0≠0:=by
   rcases pq i with o|o
   ·exact right_ne_zero_of_mul (e ▸ o)
   exact o
  have dv:X∣P i-C x*Q i:=by rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_C,e,sub_self]
  obtain ⟨R,eq⟩:=dv
  exact ⟨R,fun _=>⟨qn,by rw[←eq];ring⟩⟩
 choose R de using dec
 have deg:(T.map (evalRingHom 0)).natDegree≤3:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw[coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero,←X_dvd_iff]
  apply (mul_dvd_mul_iff_left (pow_ne_zero j (X_ne_zero (R:=L)))).mp
  rw[←coeff_C_mul,←fac,←pow_succ]
  -- All high powers of the slope carry at least three factors of X.
  exact dvd_trans (pow_dvd_pow X (show j+1≤3 by omega)) (ge.1 i hi)
 have root (i:I) (ip:p i=1):
   (R i).eval 0/(Q i).eval 0∈(T.map (evalRingHom 0)).roots.toFinset:=by
  obtain ⟨qn,e⟩:=de i ip
  have n:φ (Q i)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
    (by intro z;apply qn;rw[z,eval_zero])
  let v:=φ (R i)/φ (Q i)
  have ve:φ (Q i)*v=φ (R i):=mul_div_cancel₀ _ n
  have hv:high 0 v:=divreg qn (by rw[ve];exact high.basic _)
  have yv:y i=φ (C x)+φ X*v:=by
   apply mul_left_cancel₀ n
   rw[ye,e,map_add,map_mul,map_mul,mul_add,←ve]
   ring
  apply fanRootLow66 tn td fac jl qn ve
  rw[ge.2.2 v _ yv]
  exact fanHighLow66 N src cc yv hv (slo i)
 obtain ⟨i,ip,he⟩:=tall
 have der:(derivative (T.map (evalRingHom 0))).eval ((R i).eval 0/(Q i).eval 0)=0:=by
  rw[derivative_map]
  by_cases nz:T.derivative.map (evalRingHom 0)=0
  ·rw[nz,eval_zero]
  obtain ⟨qn,e⟩:=de i ip
  have n:φ (Q i)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
    (by intro z;apply qn;rw[z,eval_zero])
  let v:=φ (R i)/φ (Q i)
  have ve:φ (Q i)*v=φ (R i):=mul_div_cancel₀ _ n
  have hv:high 0 v:=divreg qn (by rw[ve];exact high.basic _)
  have yv:y i=φ (C x)+φ X*v:=by
   apply mul_left_cancel₀ n
   rw[ye,e,map_add,map_mul,map_mul,mul_add,←ve]
   ring
  have jt:T.derivative.natDegree≤5:=(natDegree_derivative_le T).trans (by omega)
  have je:G.derivative=C (X^j)*T.derivative:=by
   rw[fac,derivative_mul,derivative_C,zero_mul,zero_add]
  have hg:high 3 (V(v) G.derivative):=by
   rw[ge.2.1]
   exact derivativeHigh66 src cc fe yv hv he
  exact (mem_roots nz).mp (Multiset.mem_toFinset.mp (fanRootLow66 nz jt je jl qn ve hg))
 refine ⟨(T.map (evalRingHom 0)).roots.toFinset,degreeDrop66 tn deg _ (root i ip) der,
   fun i=>(R i).eval 0/(Q i).eval 0,root,?_⟩
 intro i l ip lp same
 obtain ⟨n,e⟩:=de i ip
 obtain ⟨m,a⟩:=de l lp
 have d:X∣R i*Q l-Q i*R l:=by
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,sub_eq_zero,mul_comm ((Q i).eval 0)]
  exact (div_eq_div_iff n m).mp same
 rw[e,a,show (C x*Q i+X*R i)*Q l-Q i*(C x*Q l+X*R l)=X*(R i*Q l-Q i*R l) by ring,sq]
 exact mul_dvd_mul dvd_rfl d
include N in
theorem slopeFanLow60 {I:Type} {P Q:I→ L[X]} {p:I→ℕ} {y:I→ E}
  (src:h=C a*X^4+C b*X^2+C c) (cc:X^2∣h.eval (C x))
  (small:¬(X∣b∧X^3∣h.eval (C x)))
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (fd:f.natDegree≤5) (hd:h.natDegree≤4)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0):
  fan54 P Q p 3:=by
 obtain ⟨G,gd,⟨k,gg⟩,ge⟩:=fanTermLow66 src cc small fe fd hd
 have gn:G≠0:=fun z=>gg (by rw[z,coeff_zero];exact dvd_zero _)
 obtain ⟨j,T,fac,tn⟩:=primitiveFactor gn
 have td:T.natDegree≤5:=by rw[fac,natDegree_C_mul (pow_ne_zero _ X_ne_zero)] at gd;exact gd
 have jl:j<3:=by
  by_contra! bad
  apply gg
  rw[fac,coeff_C_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ bad) _
 have dec (i:I):∃R:L[X],p i=1→(Q i).eval 0≠0∧P i=C x*Q i+X*R:=by
  by_cases ip:p i=1
  case neg=>exact ⟨0,fun u=>False.elim (ip u)⟩
  have e:(P i).eval 0=x*(Q i).eval 0:=by by_contra ne;simp[hit,ne] at ip
  have qn:(Q i).eval 0≠0:=by
   rcases pq i with o|o
   ·exact right_ne_zero_of_mul (e ▸ o)
   exact o
  have dv:X∣P i-C x*Q i:=by rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_C,e,sub_self]
  obtain ⟨R,eq⟩:=dv
  exact ⟨R,fun _=>⟨qn,by rw[←eq];ring⟩⟩
 choose R de using dec
 have deg:(T.map (evalRingHom 0)).natDegree≤3:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw[coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero,←X_dvd_iff]
  apply (mul_dvd_mul_iff_left (pow_ne_zero j (X_ne_zero (R:=L)))).mp
  rw[←coeff_C_mul,←fac,←pow_succ]
  -- All high powers of the slope carry at least three factors of X.
  exact dvd_trans (pow_dvd_pow X (show j+1≤3 by omega)) (ge.1 i hi)
 refine ⟨(T.map (evalRingHom 0)).roots.toFinset,(Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans deg),fun i=>(R i).eval 0/(Q i).eval 0,?_,?_⟩
 ·intro i ip
  obtain ⟨qn,e⟩:=de i ip
  have n:φ (Q i)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
    (by intro z;apply qn;rw[z,eval_zero])
  let v:=φ (R i)/φ (Q i)
  have ve:φ (Q i)*v=φ (R i):=mul_div_cancel₀ _ n
  have hv:high 0 v:=divreg qn (by rw[ve];exact high.basic _)
  have yv:y i=φ (C x)+φ X*v:=by
   apply mul_left_cancel₀ n
   rw[ye,e,map_add,map_mul,map_mul,mul_add,←ve]
   ring
  apply fanRootLow66 tn td fac jl qn ve
  rw[ge.2.2 v _ yv]
  exact fanHighLow66 N src cc yv hv (slo i)
 intro i l ip lp same
 obtain ⟨n,e⟩:=de i ip
 obtain ⟨m,a⟩:=de l lp
 have d:X∣R i*Q l-Q i*R l:=by
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,sub_eq_zero,mul_comm ((Q i).eval 0)]
  exact (div_eq_div_iff n m).mp same
 rw[e,a,show (C x*Q i+X*R i)*Q l-Q i*(C x*Q l+X*R l)=X*(R i*Q l-Q i*R l) by ring,sq]
 exact mul_dvd_mul dvd_rfl d
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
set_option maxHeartbeats 1600000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "ι" => emb L
variable {I:Type} [Fintype I]
section
def lowBase60 (e:ℕ):ℝ:=if e=13 then 1008/25 else 70
def lowCorePrice62 (e:ℕ):ℝ:=if e=13 then 983/25 else 69
theorem lowPositive60 {e g:ℕ} {S D R T H U:ℝ}
 (hg:0<g) (he:13≤e) (hi:e≤15) (rn:0≤R) (hn:0≤H) (hr:H≤R) (tn:0≤T)
 (ut:U≤T) (dn:0≤D) (vol:3*R+2*(g:ℝ)*T≤e)
 {W ρ F:ℝ} (hw:H≤W) (hu:U≤ρ) (fn:0≤F)
 (kind:(W=1∧ρ=1)∨(W=2∧ρ=5/6)∨(W=3∧ρ=1/2) ∨
  (W=4∧ρ=1/2∧89/10≤F)∨(W=4∧ρ=1/2∧3≤D))
 (bd:∀l:ℝ,S≤3*(etaFlex60 e)^2*ρ+6*etaFlex60 e*H+recovery60 e*g-
     (2*(g:ℝ)+D)*R+6*l*(R-zFlex60 e+etaFlex60 e*U)+3*l^2*T):
 S≤lowCorePrice62 e+F:=by
 have gn:0≤(g:ℝ):=by positivity
 have dr:=mul_nonneg dn rn
 have ut':=mul_le_mul_of_nonneg_left ut gn
 have gu:=mul_le_mul_of_nonneg_left hu gn
 have gr:=mul_le_mul_of_nonneg_left hr gn
 have gv:=mul_le_mul_of_nonneg_left vol gn
 have gl:(1:ℝ)≤g:=by exact_mod_cast hg
 by_cases large:6≤g
 ·have gg:(6:ℝ)≤g:=by exact_mod_cast large
  have ru:ρ≤1:=by rcases kind with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩<;>norm_num
  have r:=bd (2/3*g)
  have rr:=mul_nonneg gn rn
  interval_cases e
  all_goals norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r vol gv ⊢;linarith only[gg,r,ru,rr,rn,ut',vol,hr,dr,gv,fn]
 have gh:(g:ℝ)≤5:=by exact_mod_cast (by omega:g≤5)
 have box:=mul_nonneg (sub_nonneg.mpr gh) (sub_nonneg.mpr hw)
 have floor:=mul_nonneg (sub_nonneg.mpr gl) hn
 rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,hf⟩|⟨rfl,rfl,hd⟩
 ·interval_cases e
  ·have r:=bd (887/1000*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
  ·have r:=bd (847/1000*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
  ·have r:=bd (97/125*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
 ·interval_cases e
  ·have r:=bd (223/200*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
  ·have r:=bd (1049/1000*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
  ·have r:=bd (233/250*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
 ·interval_cases e
  ·have r:=bd (43/25*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
  ·have r:=bd (427/250*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
  ·have r:=bd (1423/1000*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
 ·interval_cases e
  ·have r:=bd (39/20*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn,hf]
  ·have r:=bd (97/50*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn,hf]
  ·have r:=bd (1937/1000*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn,hf]
 ·have dr':=mul_le_mul_of_nonneg_right hd rn
  interval_cases e
  ·have r:=bd (189/100*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn,dr']
  ·have r:=bd (236/125*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn,dr']
  ·have r:=bd (473/250*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn,dr']
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end UnitFlexLowBound60

section UnitFlexLowZero60
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5400
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
variable {I:Type} [Fintype I] [Nonempty I] [Infinite L]
variable {h H B f:L[X][X]} {e g d w:ℕ} {P Q:I→ L[X]} {a p:I→ℕ} {x:L}
def lowScope60 (h B:L[X][X]) (e:ℕ) (P Q:I→ L[X]) (a p:I→ℕ) (g:ℕ):ℝ:=
 let z:ℝ:=zFlex60 e/Fintype.card I
 6*z*∑i,(a i:ℝ)+6*z*etaFlex60 e*∑i,(p i:ℝ)+recovery60 e*g-
 ((resultant h B 4 e).rootMultiplicity 0:ℝ)-
 3*z^2*(∑i,∑j,kernel P Q (capW a p g 0) i j)
theorem lowBill60 (e:ℕ) (u:13≤e) (v:e≤15):
 6*zFlex60 e-(e:ℝ)-(if e=13 then (31/5:ℝ) else 123/10)≤(if e=13 then (267/10:ℝ) else 27):=by
 interval_cases e<;>norm_num[zFlex60]
private theorem highVertical63 {S R T A U ρ F:ℝ} (he:13≤e) (hi:e≤15) (hd:0<d) (rn:0≤R)
 (nn:0≤F) (ar:A≤R) (aw:A≤w) (ut:U≤T) (uo:U≤ρ)
 (kind:(w=1∧ρ=1)∨(w=4∧ρ=1/2)) (atZero:g=0→A≤2)
 (vol:3*R+(2*(g:ℝ)+3*d)*T≤(if g=0 then (15:ℝ) else e))
 (bd:∀l:ℝ,S≤3*(etaFlex60 e)^2*ρ+6*etaFlex60 e*A+recovery60 e*g-
     (2*(g:ℝ)+3*d)*R+6*l*(R-zFlex60 e+etaFlex60 e*U)+3*l^2*T):
 S+(if e=13 then (31/5:ℝ) else 123/10)*d≤lowCorePrice62 e+F:=by
 have ev:(if g=0 then (15:ℝ) else e)≤15:=by split<;>norm_cast<;>omega
 have vn:0≤2*(g:ℝ)+3*d:=by positivity
 have box:=vol.trans ev
 have bx:=mul_le_mul_of_nonneg_left box vn
 have vu:=mul_le_mul_of_nonneg_left ut vn
 have vp:=mul_le_mul_of_nonneg_left uo vn
 have gd:(1:ℝ)≤d:=by exact_mod_cast hd
 have gn:0≤(g:ℝ):=by positivity
 have ru:ρ≤1:=by rcases kind with ⟨_,rfl⟩|⟨_,rfl⟩<;>norm_num
 have b:=bd ((2*(g:ℝ)+3*d)/3)
 by_cases large:4≤g
 ·have h:(4:ℝ)≤g:=by exact_mod_cast large
  interval_cases e<;>norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at b ⊢<;>
    linarith only[b,ar,bx,box,vu,ru,nn,h,gd]
 have gh:(g:ℝ)≤3:=by exact_mod_cast (by omega:g≤3)
 rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·interval_cases e<;>norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at b vp aw ⊢<;>
    linarith only[b,aw,bx,vp,nn,gh,gd,gn]
 by_cases zero:g=0
 ·have eq:(g:ℝ)=0:=by rw[zero,Nat.cast_zero]
  have marked:=atZero zero
  have r:=bd (7/10*(2*(g:ℝ)+3*d))
  have floor:=mul_le_mul_of_nonneg_right (show 3≤2*(g:ℝ)+3*d by linarith only[gn,gd]) rn
  interval_cases e<;>norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r vp aw ⊢<;>
    linarith only[r,ar,marked,bx,vp,nn,eq,gd,floor]
 have go:(1:ℝ)≤g:=by exact_mod_cast (by omega:1≤g)
 have r:=bd (3/4*(2*(g:ℝ)+3*d))
 have floor:=mul_le_mul_of_nonneg_right (show 5≤2*(g:ℝ)+3*d by linarith only[go,gd]) rn
 interval_cases e<;>norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r vp aw ⊢<;>
   linarith only[r,ar,aw,bx,vp,nn,go,gd,gh,floor]
theorem Bench.lowCore60 (v:Bench h B e P Q a p x g)
  (he:e≤15) (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (tr:Trial H 4 P Q p w) (pos:0<d∨0<g)
  {ρ F:ℝ} (nn:0≤F)
  (kind:(w=1∧ρ=1)∨(w=2∧ρ=5/6∧d=0∧fan54 P Q p 5) ∨
   (w=3∧ρ=1/2∧d=0∧shared53 P Q p) ∨
   (w=4∧ρ=1/2∧(89/10≤F∨0<d)∧shared53 P Q p))
  (fd:f.natDegree≤5)
  (fp:0<d→f.map (evalRingHom 0)≠0)
  (fa:0<d→∀i,X^(a i)∣form f 5 (P i) (Q i))
  (via:0<d→w=4→Trial f 5 P Q p 2):
  lowScope60 h B e P Q a p g≤lowCorePrice62 e+F+(if e=13 then (267/10:ℝ) else 27)*d:=by
 obtain ⟨u,eq,rc⟩:=v.toWall.reduce fac
 let M:=capW a p g 0
 let V:=2*g+3*d
 have pm (i:I):2*p i≤M i:=by unfold M capW capV;omega
 have mp (i:I):0<M i:=by unfold M capW capV;have:=eq i;omega
 have raw (i:I):X^(3*shade a d i+V)∣form B e (P i) (Q i):=by
  apply dvd_trans _ (v.raw i)
  apply pow_dvd_pow
  unfold V
  have:=eq i
  omega
 have data:Inputs H B 4 e P Q (shade a d) (fun i=>shade a d i+V) M:=by
  refine ⟨u.hd.le,u.hn,u.bd,u.rn,.inl pr,u.qn,u.pq,u.fn,u.eq,?_,?_⟩
  ·intro i
   unfold M capW capV V
   have:=eq i
   omega
  intro i
  refine ⟨B,v.bd,by simp,fun _=>rfl,?_⟩
  intro j _
  rw[show 2*shade a d j+(shade a d j+V)=3*shade a d j+V by omega]
  exact raw j
 have cov:lowCover60 p ρ (kernel P Q M):=by
  intro η
  rcases kind with ⟨_,rfl⟩|⟨_,rfl,_,fan⟩|⟨_,rfl,_,sh⟩|⟨_,rfl,_,sh⟩
  ·simpa using tr.covered v.pq (fun i=>show p i≤M i by have:=pm i;omega) η
  ·have r:=cover54 tr v.pq pm fan (.inr (.inl rfl)) η
   norm_num at r ⊢;exact r
  all_goals
   have r:=cover54 tr v.pq pm sh.fan (.inl rfl) η
   norm_num at r ⊢;exact r
 let z:ℝ:=zFlex60 e/Fintype.card I
 let S:=6*z*∑i,(shade a d i:ℝ)+6*z*etaFlex60 e*∑i,(p i:ℝ)-
   ((resultant H B 4 e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j+recovery60 e*g
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have zn:z*Fintype.card I=zFlex60 e:=div_mul_cancel₀ _ n
 have transfer (r:S+(if e=13 then (31/5:ℝ) else 123/10)*d≤lowCorePrice62 e+F):lowScope60 h B e P Q a p g≤
    lowCorePrice62 e+F+(if e=13 then (267/10:ℝ) else 27)*d:=by
  have ss:(∑i,(a i:ℝ))=∑i,((shade a d i:ℝ)+(d:ℝ)):=by
   apply Finset.sum_congr rfl
   intro i _
   exact_mod_cast eq i
  rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
  unfold lowScope60
  simp only[ss,rc,Nat.cast_add,Nat.cast_mul]
  dsimp only[S,z,M] at r
  unfold z at zn
  linarith only[r,congrArg (fun t:ℝ=>t*d) zn,mul_le_mul_of_nonneg_right
    (lowBill60 e v.room he) (Nat.cast_nonneg (α:=ℝ) d)]
 apply transfer
 have ks (i:I):shade a d i+V=shade a d i+V:=rfl
 have en:(0:ℝ)≤6*etaFlex60 e:=by unfold etaFlex60;split<;>norm_num
 by_cases gg:0<g
 ·obtain ⟨R,T,A,U,rn,tn,an,_,ar,aw,ut,uo,vol,bd⟩:=data.lowDual60 mp tr ks (.inr rfl)
   (le_refl V) v.bd (v.prim gg) raw (etaFlex60 e) ρ en cov
  unfold V at vol bd
  push_cast at vol bd
  have vo:3*R+2*(g:ℝ)*T≤e:=by linarith only[vol,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) tn]
  by_cases wide:0<d
  ·refine highVertical63 (g:=g) v.room he wide rn nn ar aw ut uo ?_ (by intro;omega) (by rw[if_neg (by omega)];exact vol) ?_
   ·rcases kind with h|⟨_,_,h,_⟩|⟨_,_,h,_⟩|⟨u,r,_⟩
    ·exact .inl h
    ·omega
    ·omega
    exact .inr ⟨u,r⟩
   intro l
   have b:=bd z l
   rw[zn] at b
   unfold S
   linarith only[b]
  have flat:(if e=13 then (31/5:ℝ) else 123/10)*d=0:=by
   rw[show d=0 by omega]
   simp
  rw[flat,add_zero]
  refine lowPositive60 gg v.room he rn an ar tn ut (D:=3*d) (by positivity) vo aw uo nn ?_ ?_
  ·rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,hf|hd,_⟩
   ·exact .inl ⟨by norm_num,rfl⟩
   ·exact .inr (.inl ⟨by norm_num,rfl⟩)
   ·exact .inr (.inr (.inl ⟨by norm_num,rfl⟩))
   ·exact .inr (.inr (.inr (.inl ⟨by norm_num,rfl,hf⟩)))
   exact .inr (.inr (.inr (.inr ⟨by norm_num,rfl,by
    linarith only[show (1:ℝ)≤d by exact_mod_cast hd]⟩)))
  intro l
  have b:=bd z l
  rw[zn] at b
  unfold S
  linarith only[b]
 have hd:0<d:=by omega
 have pay(i:I):X^(1*shade a d i+d)∣form f 5 (P i) (Q i):=by
  apply dvd_trans _ (fa hd i)
  exact pow_dvd_pow _ (by have:=eq i;omega)
 obtain ⟨R,T,A,U,rn,tn,an,_,ar,aw,via2,ut,uo,vol,bd⟩:=data.lowProjectedPair67 mp tr ks (.inl rfl)
   (show d≤V by unfold V;omega) fd (fp hd) pay (etaFlex60 e) ρ en cov
 have g0:g=0:=by omega
 have he':=v.room
 refine highVertical63 (g:=g) he' he hd rn nn ar aw ut uo ?_ ?_ ?_ ?_
 ·rcases kind with h|⟨_,_,h,_⟩|⟨_,_,h,_⟩|⟨u,r,_⟩
  ·exact .inl h
  ·omega
  ·omega
  exact .inr ⟨u,r⟩
 ·intro _
  rcases kind with ⟨hw,_⟩|⟨_,_,h,_⟩|⟨_,_,h,_⟩|⟨u,_⟩
  ·rw[hw] at aw
   norm_num at aw
   linarith only[aw]
  ·omega
  ·omega
  refine via2 ⟨f,fd,?_,via hd u⟩
  intro i
  exact dvd_trans (pow_dvd_pow _ (by have:=eq i;omega:shade a d i≤a i)) (fa hd i)
 ·rw[g0]
  norm_num at vol ⊢
  linarith only[vol]
 intro l
 have b:=bd z l
 rw[zn] at b
 unfold V at b
 unfold S
 push_cast at b
 linarith only[b]
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {I:Type} [Fintype I] {h H f B:L[X][X]} {e d₀ g w c:ℕ} {P Q:I→ L[X]}
  {a p:I→ℕ} {x:L} {z:ℝ}
theorem slopeTwo60 {A B D:L[X]} (src:h=C A*X^4+C B*X^2+C D)
  (thin:¬(X∣B∧X∣h.eval (C x))):
  ∃T:L[X],T.eval 0=x∧¬X^3∣h.eval T:=by
 by_cases bad:X^3∣h.eval (C x)
 case neg=>exact ⟨C x,eval_C,bad⟩
 refine ⟨C x+X,by simp,fun dv=>thin ⟨?_,dvd_trans (dvd_pow_self _ (by decide)) bad⟩⟩
 rw[walk51 src] at dv
 have q:(X:L[X])^3∣B*X^2:=
  (dvd_add_right (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide:3≤4)) A)).mp ((dvd_add_right bad).mp dv)
 rw[show (3:ℕ)=1+2 by decide,pow_add,pow_one] at q
 exact (mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp q
variable [Nonempty I] [Infinite L]
def lowMarker60 (d:ℕ) (A₂:L[X]) (h:BiPoly L) (x:L):ℝ:=
 if d=0∧X^2∣A₂∧X^4∣h.eval (C x) then (if X^3∣A₂ then 23 else 89/10) else 0
theorem lowMarkerNN60 (d:ℕ) (A₂:L[X]) (h:BiPoly L) (x:L):
 0≤lowMarker60 d A₂ h x:=by unfold lowMarker60;split_ifs<;>norm_num
theorem lowOne60 (r:Repair h B e P Q a p 1 0 0 0):
 lowScope60 h B e P Q a p 0≤lowCorePrice62 e:=by
 have cap (i:I):3*a i+0+0*p i≤capW a p 0 0 i:=by unfold capW capV;omega
 have pm (i:I):p i≤capW a p 0 0 i:=by unfold capW capV;omega
 have q:=r.tariff cap pm (etaFlex60 e) (zFlex60 e/Fintype.card I) (by unfold etaFlex60;split<;>norm_num)
 unfold lowScope60 lowCorePrice62
 by_cases he:e=13
 ·simp only[if_pos he,etaFlex60,zFlex60] at q ⊢;norm_num at q ⊢;linarith only[q]
 ·simp only[if_neg he,etaFlex60,zFlex60] at q ⊢;norm_num at q ⊢;linarith only[q]
theorem lowZero60 {k:ℕ} {W F:ℝ} {u:ℕ}
 (r:Repair h B e P Q a p w 0 c u) (hc:c≤2)
 (fan:fan54 P Q p k) (nk:k=1∨k=5∨k=3∨k=2)
 (route:Route54 h 4 P Q p w W)
 (fee:3*(etaFlex60 e)^2*((k:ℝ)/(k+1))+(6*etaFlex60 e-(c:ℝ))*W+4*u≤F):
 lowScope60 h B e P Q a p 0≤F:=by
 have cap (i:I):3*a i+0+c*p i≤capW a p 0 0 i:=by
  unfold capW capV
  have:=Nat.mul_le_mul_right (p i) hc
  omega
 have pm (i:I):2*p i≤capW a p 0 0 i:=by unfold capW capV;omega
 have q:=r.tariff54 cap pm fan nk route (etaFlex60 e) (zFlex60 e/Fintype.card I)
  (by unfold etaFlex60;split<;>linarith only[show (c:ℝ)≤2 by exact_mod_cast hc])
 norm_num[lowScope60] at q ⊢
 linarith only[q,fee]

theorem lowSimple66 (r:Repair h B e P Q a p 2 0 0 0)
 (fan:fan54 P Q p 5) (bd:∀i,p i=1→a i≤2):
 lowScope60 h B e P Q a p 0≤lowCorePrice62 e:=by
 have cap (i:I):3*a i+0+0*p i≤capW a p 0 0 i:=by unfold capW capV;omega
 have pm (i:I):2*p i≤capW a p 0 0 i:=by unfold capW capV;omega
 have v:Inputs h B 4 e P Q a a (capW a p 0 0):=by
  have same:demand a p 0 0=a:=by funext i;simp[demand]
  simpa only [same,pow_zero,map_one,one_mul] using r.inputs cap
 have q:=v.fanZero66 pm fan bd r.trial (c:=0) (V:=0) (fun i=>by simp) (by omega)
  (etaFlex60 e) (zFlex60 e/Fintype.card I) (by unfold etaFlex60;split<;>norm_num)
 have k:3*(etaFlex60 e)^2*(5/6)+6*etaFlex60 e*(5/6*2)≤lowCorePrice62 e:=by
  unfold etaFlex60 lowCorePrice62;split_ifs<;>norm_num
 norm_num[lowScope60] at q ⊢
 linarith only[q,k]
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end UnitFlexLowZero60

section UnitAuxTangent64
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
variable {m:Measure L} {g B:L[X][X]} {d e:ℕ}
section
theorem topRich60 (m:Measure L) {p:L[X]} (low:p.eval 0=0):
  richV m (ι p) 1:=by
  have a:X^1∣p:=by simpa using dvd_iff_isRoot.mpr (show p.IsRoot 0 from low)
  simpa only [Nat.cast_one] using atLeast m a
theorem topSum60 [Infinite L] (h:Fac m g d) (gd:g.natDegree=d)
  (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0):
  1≤∑i,min 1 (m.val (h.α i).y):=by
  have gn:g≠0:=by intro e;rw[e,Polynomial.map_zero] at pr;contradiction
  have cn:g.coeff d≠0:=by rw[←gd];exact leadingCoeff_ne_zero.mpr gn
  have k:=topRich60 m low |>.val (inj0 cn)
  have n:=inj0 cn
  have eq:=h.anyValue 1 0
  simp only[form_far,coeff_map,one_mul,zero_mul,sub_zero] at eq
  rw[eq] at n k
  have pn:=right_ne_zero_of_mul n
  have yn:=Finset.prod_ne_zero_iff.mp pn
  rw[m.prod h.nz pn,h.noCost gd.le pr,zero_add,richV.prod_val _ _ yn] at k
  by_cases big:∃i,1≤m.val (h.α i).y
  ·obtain ⟨i,hi⟩:=big
   have b (j:Fin d) (_:j∈Finset.univ):0≤min 1 (m.val (h.α j).y):=
    le_min zero_le_one ((h.α j).oky.val (yn j (Finset.mem_univ _)))
   exact (le_min le_rfl hi).trans (Finset.single_le_sum b (Finset.mem_univ _))
  push Not at big
  simpa only [fun i=>min_eq_right (big i).le] using k
theorem topFee60 (u:Pair m) (low:(B.coeff e).eval 0=0) (tp:0≤m.val u.y)
  (ne:form (B.map ι) e u.x u.y≠0):
  min 1 (m.val u.y)≤m.val (form (B.map ι) e u.x u.y):=by
  refine richV.val ?_ ne
  unfold form
  refine richV.sum _ fun i hi=>?_
  rw[coeff_map]
  have x0:richV m (u.x^i) 0:=by simpa using u.okx.pow i
  by_cases j:i=e
  ·subst i
   rw[Nat.sub_self,pow_zero,mul_one]
   exact ((topRich60 m low).mul x0).mono (by simp)
  have h:=Finset.mem_range.mp hi
  have yt:richV m (u.y^(e-i)) (min 1 (m.val u.y)):=by
   have w:(1:ℝ)≤((e-i:ℕ):ℝ):=by exact_mod_cast (show 1≤e-i by omega)
   exact ((show richV m u.y (m.val u.y) from .inr le_rfl).pow (e-i)).mono
    ((min_le_right _ _).trans (le_mul_of_one_le_left tp w))
  exact ((richV.pol m _).dot x0).dot yt
theorem apart60 (a b:Point m) (pos:0<m.val a.pt.y)
  (hz:b.pt.y≠0∧m.val b.pt.y=0):¬0<a.depth b:=by
   intro h
   let r:Point m:=⟨far m,1,one_pos⟩
   have ra:0<r.depth a:=by
    rw[Point.near]
    simp only[r,far,Pair.det,one_mul,zero_mul,sub_zero]
    exact .inr pos
   have rb:0<r.depth b:=(lt_min ra h).trans_le ((Point.paths m).tree r a b)
   rw[Point.near] at rb
   simp only[r,far,Pair.det,one_mul,zero_mul,sub_zero] at rb
   exact (lt_irrefl 0) ((rb.resolve_left hz.1).trans_le hz.2.le)
namespace Inputs
variable {I:Type} {P Q:I→ L[X]} {a k M:I→ℕ}
theorem saveFar60 [Infinite L] (v:Inputs g B d e P Q a k M) (m:Measure L) (pos:∀i,0< M i)
  (h:Fac m g d) (r:Covers h) {R:ℝ} (rp:0< R) (mr:∀i,(M i:ℝ)≤ R)
  (low:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0) (j:Fin d):
  (Point.paths m).hit (v.tag m pos) (fun i=>2*(a i:ℝ)+k i) (h.points R rp j)
   (m.val (form (B.map ι) e (h.α j).x (h.α j).y)-min 1 (m.val (h.α j).y)) (Fin e):=by
  by_cases p:0<m.val (h.α j).y
  case neg=>
   obtain ⟨b,β,bn,ask,price⟩:=v.chargeRoot m pos h r rp mr j
   exact ⟨b,β,bn,ask,price.trans (by linarith only[min_le_right (1:ℝ) (m.val (h.α j).y),le_of_not_gt p])⟩
  let s:Point m:=⟨seed m 0,1,one_pos⟩
  have sp:s.pt.y≠0∧m.val s.pt.y=0:=⟨one_ne_zero,richV.one m⟩
  have so:¬0<(h.points R rp j).depth s:=apart60 _ _ p sp
  have nz:(Point.paths m).d (h.points R rp j) s=0:=le_antisymm (le_of_not_gt so) ((Point.paths m).nn _ _)
  refine ⟨0,fun _=>s,le_rfl,fun i e=>(apart60 (h.points R rp j) (v.tag m pos i) p
     (normalized m (qu i)) e).elim,?_⟩
  simp only[nz,Finset.sum_const_zero,add_zero,sub_nonneg]
  exact topFee60 _ low p.le ((credit h r v.bd v.rn).1 j)
end Inputs
end
namespace Inputs
variable {I:Type} [Fintype I] {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w V c:ℕ}
theorem tangentFarPos60 [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,2*p i≤ M i) (sh:fan54 P Q p 3) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (gd:g.natDegree=d) (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((3:ℝ)/(3+1))+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain ⟨m,_⟩:=measure_zero_exists L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤ R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)+V/3=m.val h.z+V/3 +
   ∑j,(Point.paths m).d (v.tag m pos i) (h.points R rp j):=by
  rw[v.exacts m pos h rp mr i]
  change _=_ + ∑j,(v.tag m pos i).depth (h.points R rp j)
  ring
 have vn:0≤(V:ℝ)/3:=by positivity
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ)+V/3)
  (h.points R rp) (m.val h.z+V/3)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y)-min 1 (m.val (h.α j).y))
  (add_nonneg h.nn vn) ex (v.saveFar60 m pos h r rp mr top qu)
  (by
   intro up
   by_cases vh:0< V
   ·exact v.chargeExtra m pos (vert vh).2 rp mr (vert vh).1
   have vv:V=0:=Nat.eq_zero_of_not_pos vh
   exact v.chargeVert m pos h rp mr (by simpa [vv] using up))
 have cov:=cover54 trial v.pq pm sh (.inr (.inr (.inl rfl))) η
 norm_num only [Nat.cast_ofNat] at cov
 rw[eq] at cov ⊢
 refine tangent54 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ _ (trial.upper v m pos h rp vn ln lu) ?_ le (by norm_num;exact cov)
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
 ·have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  rw[Finset.sum_sub_distrib]
  linarith only[eq,topSum60 h gd pr low]
theorem tangentFar60 [Infinite L] (v:Inputs g B d e P Q a k M)
  (pm:∀i,2*p i≤ M i) (sh:fan54 P Q p 3) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (gd:g.natDegree=d) (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((3:ℝ)/(3+1))+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0< M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬r i):(a i:ℝ)+V/3=0:=by
  have hc:=v.cap i
  rw[ks,zero i hi] at hc
  simp[show a i=0 by omega,show V=0 by omega]
 have sp (i:I) (hi:¬r i):(p i:ℝ)=0:=by
  have hc:=pm i;rw[zero i hi] at hc
  simp[show p i=0 by omega]
 have sn (i:I) (hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j hj=>by simp[kernel,zero j hj])
 rw[trim r _ sm,trim r _ sp,trim r _ sn]
 simp only[se]
 exact (v.restrict r).tangentFarPos60 (fun i=>i.property) (fun i=>pm i) (sh.restrict r) (trial.restrict r)
  (fun i=>ks i) (fun h=>⟨(vert h).1,(vert h).2.restrict r⟩) gd pr low top (fun i=>qu i) η z le
theorem tangentPairPos67 [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,2*p i≤ M i) (sh:fan54 P Q p 2) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (gd:g.natDegree=d) (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((2:ℝ)/(2+1))+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain ⟨m,_⟩:=measure_zero_exists L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤ R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)+V/3=m.val h.z+V/3 +
   ∑j,(Point.paths m).d (v.tag m pos i) (h.points R rp j):=by
  rw[v.exacts m pos h rp mr i]
  change _=_ + ∑j,(v.tag m pos i).depth (h.points R rp j)
  ring
 have vn:0≤(V:ℝ)/3:=by positivity
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ)+V/3)
  (h.points R rp) (m.val h.z+V/3)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y)-min 1 (m.val (h.α j).y))
  (add_nonneg h.nn vn) ex (v.saveFar60 m pos h r rp mr top qu)
  (by
   intro up
   by_cases vh:0< V
   ·exact v.chargeExtra m pos (vert vh).2 rp mr (vert vh).1
   have vv:V=0:=Nat.eq_zero_of_not_pos vh
   exact v.chargeVert m pos h rp mr (by simpa [vv] using up))
 have cov:=cover54 trial v.pq pm sh (.inr (.inr (.inr rfl))) η
 norm_num only [Nat.cast_ofNat] at cov
 rw[eq] at cov ⊢
 refine tangent54 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ _ (trial.upper v m pos h rp vn ln lu) ?_ le (by norm_num;exact cov)
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
 ·have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  rw[Finset.sum_sub_distrib]
  linarith only[eq,topSum60 h gd pr low]
theorem tangentPair67 [Infinite L] (v:Inputs g B d e P Q a k M)
  (pm:∀i,2*p i≤ M i) (sh:fan54 P Q p 2) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (gd:g.natDegree=d) (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((2:ℝ)/(2+1))+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0< M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬r i):(a i:ℝ)+V/3=0:=by
  have hc:=v.cap i
  rw[ks,zero i hi] at hc
  simp[show a i=0 by omega,show V=0 by omega]
 have sp (i:I) (hi:¬r i):(p i:ℝ)=0:=by
  have hc:=pm i;rw[zero i hi] at hc
  simp[show p i=0 by omega]
 have sn (i:I) (hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j hj=>by simp[kernel,zero j hj])
 rw[trim r _ sm,trim r _ sp,trim r _ sn]
 simp only[se]
 exact (v.restrict r).tangentPairPos67 (fun i=>i.property) (fun i=>pm i) (sh.restrict r) (trial.restrict r)
  (fun i=>ks i) (fun h=>⟨(vert h).1,(vert h).2.restrict r⟩) gd pr low top (fun i=>qu i) η z le
end Inputs

end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
end UnitAuxTangent64

section UnitFlexOutsideBound63
section
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
def zShared60 (e:ℕ):ℝ:=if e=13 then 17/4 else 172/25
namespace Outside
variable {h B:L[X][X]} {e c v t:ℕ} {P Q:I→ L[X]}
section
/-- The net order after removing both vertical factors is V-k.
The opposite shifts in the resultant account for the factor on the right. -/
theorem fee68 {n z bound credit:ℝ} (pos:0<n) (r:ℕ) (nc:0≤credit)
  (ze:(z=zFlex60 e ∧ bound=(if e=13 then 267/10 else 28)) ∨
      (z=zFlex60 e ∧ bound=(if e=13 then 267/10 else 27) ∧ (e=14 → (r:ℝ)≤10*credit)) ∨
      (z=zShared60 e ∧ bound=(if e=13 then 1/2 else 31/2)))
  (lo:13≤e) (hi:e≤15) {a b K R S:ℝ} (V k:ℕ)
  (te:a=b+n*c) (sp:v=0∨r=0)
  (net:V+2*t+r=3*c+2*v+k)
  (rt:S+(c:ℝ)*e+4*r=R+4*k)
  (p:6*(z/n)*(b+n*((V:ℝ)/3))≤ S+(V:ℝ)/3*e+3*(z/n)^2*K):
  6*(z/n)*a+recovery60 e*v-R-3*(z/n)^2*K≤bound*c+19*t+credit:=by
 have h:6*(z/n)*(b+n*((V:ℝ)/3))=6*(z/n)*a-6*z*c+2*z*V:=by
  rw[te];field_simp;ring
 rw[h] at p
 have sum:(V:ℝ)+2*t+r=3*c+2*v+k:=by exact_mod_cast net
 have vp:0≤(v:ℝ):=by positivity
 have tp:0≤(t:ℝ):=by positivity
 have cp:0≤(c:ℝ):=by positivity
 have vp':0≤(V:ℝ):=by positivity
 have kp:0≤(k:ℝ):=by positivity
 rcases ze with ⟨rfl,rfl⟩|⟨rfl,rfl,lead⟩|⟨rfl,rfl⟩
 all_goals
  first
  | have ok14:(if e=14 then (r:ℝ) else 0)≤10*credit:=by
     split
     ·rename_i eq; exact lead eq
     linarith only[nc]
  | have ok14:0≤10*credit:=by linarith only[nc]
 all_goals
  rcases sp with sp|sp
  ·have h0:(v:ℝ)=0:=by exact_mod_cast sp
   interval_cases e <;>norm_num[recovery60,zFlex60,zShared60] at p rt ok14 ⊢<;>
     linarith only[p,rt,sum,h0,cp,vp',tp,kp,nc,ok14]
  have h0:(r:ℝ)=0:=by exact_mod_cast sp
  interval_cases e <;>norm_num[recovery60,zFlex60,zShared60] at p rt ok14 ⊢<;>
    linarith only[p,rt,sum,h0,cp,vp',tp,kp,nc,ok14,vp]

theorem billed68 [Fintype I] [Infinite L] {z bound rate credit:ℝ} (pos:0< Fintype.card I) (nc:0≤credit)
  (ze:(((z=zFlex60 e ∧ bound=(if e=13 then 267/10 else 28)) ∨
      (z=zFlex60 e ∧ bound=(if e=13 then 267/10 else 27) ∧ (e=14 → ∀r:ℕ, C (X^r)∣B → (r:ℝ)≤10*credit)) ∨
      (z=zShared60 e ∧ bound=(if e=13 then 1/2 else 31/2))) ∧ rate=recovery60 e) ∨ (e=14 ∧ z=14/3 ∧ bound=2 ∧ rate=28/3)) (lo:13≤ e) (hi:e≤15) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤ e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=capV a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+rate*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    ≤bound*c+19*t+credit:=by
  intro n a M
  let b:=fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))
  have eq (i:I):a i=b i+c:=(charge h _ _ _ _ (fn i)).2
  have bn:B≠0:=by intro e0;rw[e0] at rn;simp at rn
  obtain ⟨r,G,fac,pr⟩:=primitiveFactor bn
  have sp:v=0∨r=0:=by
   by_cases hv:v=0
   ·exact .inl hv
   right
   by_contra hr
   apply vp (by omega)
   simp [fac,hr]
  have nz:G≠0:=by intro f;rw[f,Polynomial.map_zero] at pr;contradiction
  have gd:G.natDegree≤e:=by
   rw[fac,natDegree_mul (C_ne_zero.mpr (pow_ne_zero r X_ne_zero)) nz,natDegree_C,zero_add] at bd
   exact bd
  have rn0:resultant (C (X^c)*h) G 4 e≠0:=by
   rw[fac,resultant_C_mul_right] at rn
   exact right_ne_zero_of_mul rn
  let V:=3*c+2*v-(2*t+r)
  let k:=2*t+r-(3*c+2*v)
  have net:V+2*t+r=3*c+2*v+k:=by unfold V k;omega
  have re:Repair h (C (X^k)*G) e P Q b (fun _=>0) 0 V 0 0:=by
   refine ⟨Or.inl (fun _=>rfl),?_,(natDegree_C_mul_le _ _).trans gd,(costs rn0 _).1,Or.inl hn,?_,
    qn,pq,fun i=>(charge _ _ _ _ _ (fn i)).1,fun i=>rfl,?_,fun a=>by omega⟩
   ·have f:h≠0:=by intro z;rw[z,Polynomial.map_zero] at hn;contradiction
    rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero c X_ne_zero)) f,natDegree_C,zero_add] at hd
    exact hd
   ·intro pos
    rw[show k=0 by unfold V at pos;unfold k;omega,pow_zero,C_1,one_mul]
    exact ⟨rfl,pr⟩
   intro i
   have g:=raw i
   rw[fac,formC G e (P i) (Q i) (X^r),←mul_assoc,←pow_add] at g
   rw[formC]
   have cancel:X^(2*t+r)≠(0:L[X]):=pow_ne_zero _ X_ne_zero
   apply (mul_dvd_mul_iff_left cancel).mp
   rw[←pow_add,mul_left_comm]
   change X^(2*t+r+(3*b i+V))∣X^k*(X^(2*t+r)*form G e (P i) (Q i))
   have ii:2*t+r+(3*b i+V)=k+(3*a i+2*v):=by rw[eq];omega
   rw[ii,pow_add]
   exact mul_dvd_mul_left _ g
  have m (i:I):3*b i+V+0*0≤ M i:=by
   change _≤3*a i+2*v+2*0
   rw[eq];unfold V;omega
  have q:=re.tariff m (fun i=>Nat.zero_le _) 0 (z/n) (by norm_num)
  have cost:(rootMultiplicity 0 (resultant h (C (X^k)*G) 4 e):ℝ)+(c:ℝ)*e+4*r=
   (rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e):ℝ)+4*k:=by
   have hr:rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)=
     rootMultiplicity 0 (resultant (C (X^c)*h) G 4 e)+r*4:=by
    rw[fac,resultant_C_mul_right,←pow_mul,mul_comm]
    simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=r*4) rn0
   exact_mod_cast (show rootMultiplicity 0 (resultant h (C (X^k)*G) 4 e)+c*e+4*r=
     rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)+4*k by have:=(costs rn0 k).2;omega)
  have te:(∑i,(a i:ℝ))=(∑i,(b i:ℝ))+n*c:=by
    simp only[eq,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,
     Finset.card_univ,nsmul_eq_mul,n]
  simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_zero,
   mul_zero,zero_mul,zero_pow (by decide:(2:ℕ)≠0),sub_zero,add_zero] at q
  have np:0<n:=by unfold n;exact_mod_cast pos
  rcases ze with ⟨ze,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  ·apply fee68 (n:=n) (b:=∑i,(b i:ℝ)) np r nc _ lo hi V k te sp net cost q
   rcases ze with z0|⟨z0,bd0,pay⟩|z0
   ·exact .inl z0
   ·exact .inr (.inl ⟨z0,bd0,fun eq=>pay eq r ⟨G,fac⟩⟩)
   exact .inr (.inr z0)
  apply le_trans _ (le_add_of_nonneg_right nc)
  have sum:(V:ℝ)+2*t+r=3*c+2*v+k:=by exact_mod_cast net
  have h:6*((14/3)/n)*((∑i,(b i:ℝ))+n*((V:ℝ)/3))=
    6*((14/3)/n)*(∑i,(a i:ℝ))-28*c+28/3*V:=by rw[te];field_simp;ring
  rw[h] at q
  norm_num at q cost
  rcases sp with sp|sp
  ·subst v
   norm_num at q sum ⊢
   linarith only[q,cost,sum,Nat.cast_nonneg (α:=ℝ) t,Nat.cast_nonneg (α:=ℝ) V]
  subst r
  norm_num at cost sum
  linarith only[q,cost,sum,Nat.cast_nonneg (α:=ℝ) t,Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) k]
theorem billed65 [Fintype I] [Infinite L] {z bound rate:ℝ} (pos:0< Fintype.card I)
  (ze:(((z=zFlex60 e ∧ bound=(if e=13 then 267/10 else 28)) ∨
      (z=zShared60 e ∧ bound=(if e=13 then 1/2 else 31/2))) ∧ rate=recovery60 e) ∨ (e=14 ∧ z=14/3 ∧ bound=2 ∧ rate=28/3)) (lo:13≤ e) (hi:e≤15) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤ e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=capV a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+rate*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    ≤bound*c+19*t:=by
  apply le_trans _ (le_of_eq (add_zero _))
  apply billed68 pos (le_refl (0:ℝ)) _ lo hi hd bd rn hn vp qn pq fn raw
  exact ze.imp_left (fun h=>⟨h.1.imp_right Or.inr,h.2⟩)
theorem billed63 [Fintype I] [Infinite L] {z bound:ℝ} (pos:0< Fintype.card I)
  (ze:(z=zFlex60 e ∧ bound=(if e=13 then 267/10 else 28)) ∨
      (z=zShared60 e ∧ bound=(if e=13 then 1/2 else 31/2))) (lo:13≤ e) (hi:e≤15) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤ e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=capV a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+recovery60 e*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    ≤bound*c+19*t:=by
  exact billed65 pos (.inl ⟨ze,rfl⟩) lo hi hd bd rn hn vp qn pq fn raw
end
end Outside
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
end
end UnitFlexOutsideBound63
