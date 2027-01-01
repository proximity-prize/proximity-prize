import ProximityPrize.SubmissionLower.HarvestStep18
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18
open Scalar7109.Discs Polynomial Finset
open scoped Classical
variable {k:Type} [Field k] {n d r s D z₀ e x y:ℕ}
 {P Q:Biv k} {α β:k}
def height (D:ℕ) (P:Biv k):ℕ:=
 P.support.sup fun i=>(P.coeff i).natDegree+D*i
theorem height_le:height D P≤z₀↔ ∀i,P.coeff i≠0→(P.coeff i).natDegree+D*i≤z₀:=by
 simp only[height,Finset.sup_le_iff,mem_support_iff]
theorem height_floor (h:P≠0) (D:ℕ):D*P.natDegree≤height D P:=by
 have h₁:P.coeff P.natDegree≠0:=by
  rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr h
 exact(Nat.le_add_left _ _).trans (height_le.mp le_rfl _ h₁)
theorem height_mul (hp:P≠0) (hq:Q≠0) (D:ℕ):
  height D P+height D Q≤height D (P*Q):=by
 have h:low (highGauge k) (-(D:ℤ)) (P*Q) (-(height D (P*Q):ℤ)):=by
  intro i hi
  have:=(height_le.mp le_rfl:∀i,(P*Q).coeff i≠0 →
   ((P*Q).coeff i).natDegree+D*i≤height D (P*Q)) i hi
  simp only[highGauge,neg_mul]
  push_cast at *
  omega
 obtain⟨i,hi,he⟩:=P.support.exists_mem_eq_sup (Polynomial.support_nonempty.mpr hp)
  (fun i=>(P.coeff i).natDegree+D*i)
 obtain⟨j,hj,hf⟩:=Q.support.exists_mem_eq_sup (Polynomial.support_nonempty.mpr hq)
  (fun i=>(Q.coeff i).natDegree+D*i)
 have hs:=split_low _ _ h i j (mem_support_iff.mp hi) (mem_support_iff.mp hj)
 simp only[highGauge,neg_mul] at hs
 unfold height at hs ⊢
 rw[he,hf]
 omega
/-- The Sylvester determinant consumes d² shifts of height D. -/
theorem high (hp:P≠0) (hd:P.natDegree=d) (hd':0<d) (D:ℕ):
  (res P d).natDegree+D*(d*d)≤(d+(d-1))*height D P:=by
 let z₀:=height D P
 have hz:D*d≤z₀:=hd ▸ height_floor hp D
 have hZ:D≤z₀:=(Nat.le_mul_of_pos_right _ hd').trans hz
 have hle:=height_le.mp (show height D P≤z₀ from le_rfl)
 let r (i:Fin (d+(d-1))):=D*i.val
 let c (j:Fin (d+(d-1))):ℕ:=j.addCases
  (fun x:Fin d=>z₀-D+D*x.val) (fun x:Fin (d-1)=>z₀+D*x.val)
 have eq:(∑j,c j)+D*(d*d)=(d+(d-1))*z₀+∑i,r i:=by
  unfold c r
  rw[Fin.sum_univ_add,Fin.sum_univ_add]
  simp only[Fin.addCases_left,Fin.addCases_right,Fin.coe_castAdd,Fin.val_natAdd,
   Nat.mul_add,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  obtain⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hd'.ne'
  obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le hZ
  rw[hq,Nat.add_sub_cancel_left,Nat.succ_sub_one,Nat.succ_eq_add_one]
  ring
 have he:(res P d).natDegree≤(d+(d-1))*z₀-D*(d*d):=by
  apply det_high r c
  · intro i j
    unfold sylvester r c
    rw[Matrix.of_apply]
    induction j using Fin.addCases with
    | left j=>
     rw[Fin.addCases_left,Fin.addCases_left]
     split
     next hj=>
      rw[coeff_derivative]
      intro hn
      have he:=hle _ (left_ne_zero_of_mul hn)
      refine(Nat.add_le_add_right (natDegree_mul_le ..) _).trans ?_
      rw[←Nat.cast_succ,natDegree_natCast,add_zero]
      rw[Nat.mul_succ,Nat.mul_sub] at he
      have:=Nat.mul_le_mul_left D hj.1
      omega
     exact fun hn=>(hn rfl).elim
    | right j=>
     rw[Fin.addCases_right,Fin.addCases_right]
     split
     next hj=>
      intro hn
      have he:=hle _ hn
      rw[Nat.mul_sub] at he
      have:=Nat.mul_le_mul_left D hj.1
      omega
     exact fun hn=>(hn rfl).elim
  omega
 have ht:D*(d*d)≤(d+(d-1))*z₀:=by
  rw[←Nat.mul_assoc,Nat.mul_comm (D*d)]
  exact Nat.mul_le_mul (by omega) hz
 exact(Nat.add_le_add_right he _).trans_eq (Nat.sub_add_cancel ht)
theorem taper {m:ℕ} (h:m≤n):
  2*(∑i:Fin n,(m-i.val))=m*(m+1):=by
 induction n generalizing m with
 | zero=>simp[show m=0 by omega]
 | succ n ih=>
  rcases m with _|m
  · simp
  rw[Fin.sum_univ_succ,Nat.mul_add]
  simp only[Fin.val_zero,Nat.sub_zero,Fin.val_succ,Nat.succ_sub_succ_eq_sub]
  rw[ih (by omega:m≤n)]
  ring
def row (d r:ℕ) (i:Fin (d+(d-1))):=2*r-1-i.val
def col (d r:ℕ) (j:Fin (d+(d-1))):ℕ:=
 j.addCases (fun x:Fin d=>r-x.val) (fun x:Fin (d-1)=>r-1-x.val)
theorem slope (h:r≤d):(∑i,row d r i)=(∑j,col d r j)+r*(r-1):=by
 apply Nat.eq_of_mul_eq_mul_left (show 0<2 by decide)
 unfold row col
 conv_rhs=>
  arg 2
  arg 1
  rw[Fin.sum_univ_add]
 simp only[Fin.addCases_left,Fin.addCases_right]
 rw[Nat.mul_add,Nat.mul_add,taper h,taper (show r-1≤d-1 by omega),
  taper (show 2*r-1≤d+(d-1) by omega)]
 rcases r with _|r
 · decide
 rw[Nat.succ_sub_one,show 2*(r+1)-1=2*r+1 by omega]
 ring
theorem det_order {A:Matrix (Fin n) (Fin n) (Polynomial k)}
  (u v:Fin n→ℕ)
  (hw:∀i j,A i j≠0→u i≤v j+2*rootMultiplicity α (A i j))
  (hh:2*e+∑j,v j≤ ∑i,u i):
  (Polynomial.X-C α)^e∣A.det:=by
 rw[Matrix.det_apply']
 refine dvd_sum fun σ _=>dvd_mul_of_dvd_right ?_ _
 by_cases hz: ∏j,A (σ j) j=0
 · rw[hz];exact dvd_zero _
 have h:=sum_le_sum (s:=univ) (fun j hj=>hw (σ j) j (fun he=>hz (prod_eq_zero hj he)))
 rw[Equiv.sum_comp σ u,sum_add_distrib,←mul_sum] at h
 refine(pow_dvd_pow _ (by omega:e≤∑j,rootMultiplicity α (A (σ j) j))).trans ?_
 rw[←prod_pow_eq_pow_sum]
 exact prod_dvd_prod_of_dvd _ _ (fun j _=>pow_rootMultiplicity_dvd _ _)
theorem energy_identity (h:x≤y) (h':y≤2*x):
  (2*x-y)*(2*x-y-1)+y*(y-1)=2*(x*(x-1)+(y-x)^2):=by
 have add (t:ℕ):t*(t-1)+t=t*t:=by
  cases t with
  | zero=>rfl
  | succ t=>rw[Nat.succ_sub_one];ring
 have hm:=Nat.sub_add_cancel h'
 have hn:=Nat.sub_add_cancel h
 nlinarith [add (2*x-y),add y,add x,congrArg (fun t:ℕ=>t*t) hm,
  congrArg (fun t:ℕ=>t*t) hn,congrArg (fun t:ℕ=>t*y) hm,
  congrArg (fun t:ℕ=>t*x) hn]
def energy (α β:k) (P:Biv k):ℕ:=
 let x:=level α β 1 P
 x*(x-1)+(level α β 2 P-x)^2
theorem energy_dvd (hp:Irreducible P) (hd:0<P.natDegree) (α β:k):
  (Polynomial.X-C α)^energy α β P∣res P P.natDegree:=by
 let d:=P.natDegree
 let x:=level α β 1 P
 let y:=level α β 2 P
 let r:=2*x-y
 have hs:x≤y∧y≤2*x:=level_shape hp.ne_zero α β
 have hy:y≤d:=level_cap hp hd α β
 have hr:r≤d:=by unfold r;omega
 have hc (i:ℕ) (h:(taylor (C β) P).coeff i≠0):
   (r-i)+(y-i)≤2*rootMultiplicity α ((taylor (C β) P).coeff i):=by
  have h₁:x≤1*rootMultiplicity α ((taylor (C β) P).coeff i)+i:=level_le h α 1
  have h₂:y≤2*rootMultiplicity α ((taylor (C β) P).coeff i)+i:=level_le h α 2
  unfold r
  omega
 rw[←Scalar7109.Discs.move (P:=P) rfl (C β)]
 unfold res
 refine det_order (fun i=>row d r i+row d y i) (fun j=>col d r j+col d y j) ?_ ?_
 · intro i j
   unfold sylvester row col
   rw[Matrix.of_apply]
   induction j using Fin.addCases with
   | left j=>
    rw[Fin.addCases_left,Fin.addCases_left,Fin.addCases_left]
    split
    next hj=>
     rw[coeff_derivative]
     intro hn
     have h:=hc _ (left_ne_zero_of_mul hn)
     have ht:=(le_rootMultiplicity_iff hn).mpr
      (dvd_mul_of_dvd_left (pow_rootMultiplicity_dvd _ α) _)
     have:=hj.1
     omega
    exact fun hn=>(hn rfl).elim
   | right j=>
    rw[Fin.addCases_right,Fin.addCases_right,Fin.addCases_right]
    split
    next hj=>
     intro hn
     have h:=hc _ hn
     have:=hj.1
     omega
    exact fun hn=>(hn rfl).elim
 rw[sum_add_distrib,sum_add_distrib,slope hr,slope hy]
 have he:r*(r-1)+y*(y-1)=2*energy α β P:=energy_identity hs.1 hs.2
 rw[←he]
 exact le_of_eq (by ac_rfl)
variable (K:Type) [Field K] [Algebra (Polynomial k) K] [IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
local notation "φ" => algebraMap (Polynomial k) K
include K in
theorem resultant_ne (hp:Irreducible P) (hd:0<P.natDegree)
  (hu:P.natDegree<2130706433):res P P.natDegree≠0:=by
 have hi:Function.Injective φ:=IsFractionRing.injective _ _
 have hm:=((prim hp hd).irreducible_iff_irreducible_map_fraction_map (K:=K)).mp hp
 have hc:=Aster71.Pool.derivative_regular hm (by rw[natDegree_map_eq_of_injective hi];exact hu)
 intro he
 have hx:=Aster71.Pool.resultant_long hm.ne_zero (natDegree_derivative_le _) hc
 rw[derivative_map,natDegree_map_eq_of_injective hi,resultant_map_map] at hx
 exact hx (by unfold res at he;rw[he,map_zero])
variable {ι:Type} [Fintype ι] {pin msg:ι→k}
include K in
theorem energy_bound (hi:Function.Injective pin) (hp:Irreducible P)
  (hd:0<P.natDegree) (hu:P.natDegree<2130706433) (D:ℕ) (msg:ι→k):
  (∑i,energy (pin i) (msg i) P)+D*(P.natDegree*P.natDegree) ≤
   (P.natDegree+(P.natDegree-1))*height D P:=by
 have hn:=resultant_ne K hp hd hu
 have h₁:=sum_le_sum (s:=univ) fun i _=>
  (le_rootMultiplicity_iff hn).mpr (energy_dvd hp hd (pin i) (msg i))
 exact(Nat.add_le_add_right (h₁.trans (Scalar7109.Discs.total hi hn)) _).trans (high hp.ne_zero rfl hd D)
end Aster71.Disc18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18
open Scalar7109.Discs Polynomial Finset
open scoped Classical
open Aster71.Contact Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
variable{k:Type} [Field k]{H:Form k}{ν:Shape}{u D:ℕ}
/-- The coefficient of a fixed derivative multi-index, keeping the zeroth coordinate. -/
def fiber(H:Form k)(ν:Shape):Biv k:=
 ∑i∈range (H.totalDegree+1),Polynomial.monomial i
  (H.coeff (ν+Finsupp.single 0 i))
theorem degree_index(ν:Shape)(i:ℕ):
  (ν+Finsupp.single 0 i).degree=ν.degree+i:=by
 rw[deg_eq,deg_eq ν]
 simp[Finsupp.add_apply,Finsupp.single_apply]
 omega
theorem fiber_coeff(H:Form k)(ν:Shape)(r:ℕ):
  (fiber H ν).coeff r=H.coeff (ν+Finsupp.single 0 r):=by
 change (lcoeff (Polynomial k) r) (fiber H ν)=_
 rw[fiber,map_sum]
 simp only[lcoeff_apply,Polynomial.coeff_monomial,Finsupp.single_apply]
 rw[sum_ite_eq']
 split
 · rfl
 next h=>
  symm
  apply MvPolynomial.notMem_support_iff.mp
  intro hx
  have hh:=MvPolynomial.le_totalDegree hx
  change (ν+Finsupp.single 0 r).degree≤H.totalDegree at hh
  rw[degree_index] at hh
  exact h (mem_range.mpr (by omega))
theorem fiber_degree(h:fiber H ν≠0):
  (fiber H ν).natDegree+ν.degree≤H.totalDegree:=by
 have hn:=leadingCoeff_ne_zero.mpr h
 rw[←coeff_natDegree,fiber_coeff] at hn
 have he:=MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)
 change (ν+Finsupp.single 0 (fiber H ν).natDegree).degree≤H.totalDegree at he
 rwa[degree_index,add_comm] at he
theorem fiber_height(h:fiber H ν≠0)(D:ℕ):
  height D (fiber H ν)+D*ν.degree≤altitude D H:=by
 obtain⟨i,hi,he⟩:=(fiber H ν).support.exists_mem_eq_sup (Polynomial.support_nonempty.mpr h)
  (fun i=>((fiber H ν).coeff i).natDegree+D*i)
 unfold height
 rw[he,fiber_coeff]
 rw[Polynomial.mem_support_iff,fiber_coeff] at hi
 have hw:=Raw.ceiling D H _ (MvPolynomial.mem_support_iff.mpr hi)
 rw[degree_index,Nat.mul_add] at hw
 omega
theorem erase_ne{x:Shape}(hx:x∈H.support):
  fiber H (x.erase 0)≠0:=by
 intro hz
 have h:=fiber_coeff H (x.erase 0) (x 0)
 rw[hz,coeff_zero,add_comm,Finsupp.single_add_erase] at h
 exact MvPolynomial.mem_support_iff.mp hx h.symm
theorem max_index(hn:H≠0)(hi:Raw.index H=u):
  ∃ν:Shape,ν 0=0∧ord ν=u∧fiber H ν≠0:=by
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hn) ord
 have ht:ord x=u:=he.symm.trans hi
 refine⟨x.erase 0,Finsupp.erase_same ..,?_,erase_ne hx⟩
 simpa[ord_eq] using ht
theorem quadratic_six(hi:Raw.index H=6)(hy:H.degreeOf 3=2):
  ∃ν:Shape,ν 0=0∧ord ν=6∧ν.degree=2∧fiber H ν≠0:=by
 have hn:H≠0:=fun he=>by simp[he] at hy
 obtain⟨x,hx,hm⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hn)
  (fun x=>x 3)
 rw[MvPolynomial.degreeOf_eq_sup,hm] at hy
 have ht:ord x≤6:=(Finset.le_sup (f:=ord) hx).trans_eq hi
 rw[ord_eq] at ht
 refine⟨x.erase 0,Finsupp.erase_same ..,?_,?_,erase_ne hx⟩
 · simp[ord_eq];omega
 · simp[deg_eq];omega
end Aster71.Disc18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18.Triad18
open Scalar7109.Discs Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n d r s D z₀ e x y q i:ℕ}
 {P Q:Biv k}{α β:k}
def mid(α β:k)(P:Biv k):=
 sInf {n:ℕ | ∃i,(taylor (C β) P).coeff i≠0 ∧
  n=3*rootMultiplicity α ((taylor (C β) P).coeff i)+2*i}
theorem mid_le(h:(taylor (C β) P).coeff i≠0)(α:k):
  mid α β P≤3*rootMultiplicity α ((taylor (C β) P).coeff i)+2*i:=
 Nat.sInf_le ⟨i,h,rfl⟩
theorem mid_attain(hp:P≠0)(α β:k):
  ∃i,(taylor (C β) P).coeff i≠0 ∧
   mid α β P=3*rootMultiplicity α ((taylor (C β) P).coeff i)+2*i:=by
 have hi:(taylor (C β) P).coeff (taylor (C β) P).natDegree≠0:=by
  rw[coeff_natDegree,leadingCoeff_taylor]
  exact leadingCoeff_ne_zero.mpr hp
 apply Nat.sInf_mem (s:={n:ℕ | ∃i,(taylor (C β) P).coeff i≠0 ∧
  n=3*rootMultiplicity α ((taylor (C β) P).coeff i)+2*i})
 exact⟨_,_,hi,rfl⟩
theorem mid_mul(hp:P≠0)(hq:Q≠0)(α β:k):
  mid α β (P*Q)≤ mid α β P+mid α β Q:=by
 obtain⟨i,hi,he⟩:=mid_attain hp α β
 obtain⟨j,hj,hf⟩:=mid_attain hq α β
 have hl:low (localGauge α 3) 2 (taylor (C β) P*taylor (C β) Q)
   (mid α β (P*Q)):=by
  rw[←taylor_mul]
  intro b hb
  simp only[localGauge]
  exact_mod_cast mid_le hb α
 have hx:=split_low _ _ hl i j hi hj
 simp only[localGauge] at hx
 omega
theorem mid_shape(hp:P≠0)(α β:k):
  level α β 1 P+level α β 2 P≤mid α β P ∧
  mid α β P≤3*level α β 1 P∧mid α β P≤2*level α β 2 P:=by
 obtain⟨i,hi,he⟩:=mid_attain hp α β
 obtain⟨j,hj,hj'⟩:=attained hp α β 1
 obtain⟨l,hl,hl'⟩:=attained hp α β 2
 have h₁:=level_le hi α 1
 have h₂:=level_le hi α 2
 have h₃:=mid_le hj α
 have h₄:=mid_le hl α
 omega
theorem order_six{A:Matrix (Fin n) (Fin n) (Polynomial k)}
  (u v:Fin n→ℕ)
  (hw:∀i j,A i j≠0→u i≤v j+6*rootMultiplicity α (A i j))
  (hh:6*e+∑j,v j≤ ∑i,u i):
  (Polynomial.X-C α)^e∣A.det:=by
 rw[Matrix.det_apply']
 refine dvd_sum fun σ _=>dvd_mul_of_dvd_right ?_ _
 by_cases hz: ∏j,A (σ j) j=0
 · rw[hz];exact dvd_zero _
 have h:=sum_le_sum (s:=univ) (fun j hj=>hw (σ j) j (fun he=>hz (prod_eq_zero hj he)))
 rw[Equiv.sum_comp σ u,sum_add_distrib,←mul_sum] at h
 refine(pow_dvd_pow _ (by omega:e≤∑j,rootMultiplicity α (A (σ j) j))).trans ?_
 rw[←prod_pow_eq_pow_sum]
 exact prod_dvd_prod_of_dvd _ _ (fun j _=>pow_rootMultiplicity_dvd _ _)
def density(x y q:ℕ):=x*(x-1)+(y-x)^2+(q-(x+y))^2
theorem triad_identity(h:x≤y)(h₀:x+y≤q)
  (h₁:q≤3*x)(h₂:q≤2*y)
  (hr:r=3*x-q)(hs:s=2*q-3*y):
  2*(r*(r-1))+s*(s-1)+3*(y*(y-1))=6*density x y q:=by
 have add (t:ℕ):t*(t-1)+t=t*t:=by
  cases t with
  | zero=>rfl
  | succ t=>rw[Nat.succ_sub_one];ring
 have hr':r+q=3*x:=by omega
 have hs':s+3*y=2*q:=by omega
 have hq':q-(x+y)+(x+y)=q:=by omega
 have hy':y-x+x=y:=by omega
 unfold density
 nlinarith only[add r,add s,add x,add y,hr',hs',hq',hy',
  congrArg (fun t:ℕ=>t*t) hr',congrArg (fun t:ℕ=>t*t) hs',
  congrArg (fun t:ℕ=>t*t) hq',congrArg (fun t:ℕ=>t*t) hy',
  congrArg (fun t:ℕ=>t*q) hr',congrArg (fun t:ℕ=>t*y) hs',
  congrArg (fun t:ℕ=>t*(x+y)) hq',congrArg (fun t:ℕ=>t*x) hy']
def load(α β:k)(P:Biv k):=density (level α β 1 P) (level α β 2 P) (mid α β P)
theorem load_dvd(hp:Irreducible P)(hd:0<P.natDegree)(α β:k):
  (Polynomial.X-C α)^load α β P∣res P P.natDegree:=by
 let d:=P.natDegree
 let x:=level α β 1 P
 let y:=level α β 2 P
 let q:=mid α β P
 let r:=3*x-q
 let s:=2*q-3*y
 have hv:x+y≤q∧q≤3*x∧q≤2*y:=mid_shape hp.ne_zero α β
 have hs:x≤y∧y≤2*x:=level_shape hp.ne_zero α β
 have hy:y≤d:=level_cap hp hd α β
 have hr:r≤d:=by unfold r;omega
 have hs':s≤d:=by unfold s;omega
 have hc (i:ℕ) (h:(taylor (C β) P).coeff i≠0):
   2*(r-i)+(s-i)+3*(y-i)≤6*rootMultiplicity α ((taylor (C β) P).coeff i):=by
  have h₁:x≤1*rootMultiplicity α ((taylor (C β) P).coeff i)+i:=level_le h α 1
  have h₂:y≤2*rootMultiplicity α ((taylor (C β) P).coeff i)+i:=level_le h α 2
  have h₃:q≤3*rootMultiplicity α ((taylor (C β) P).coeff i)+2*i:=mid_le h α
  unfold r s
  omega
 rw[←Scalar7109.Discs.move (P:=P) rfl (C β)]
 unfold res
 refine order_six (fun i=>2*row d r i+row d s i+3*row d y i) (fun j=>2*col d r j+col d s j+3*col d y j) ?_ ?_
 · intro i j
   unfold sylvester row col
   rw[Matrix.of_apply]
   induction j using Fin.addCases with
   | left j=>
    rw[Fin.addCases_left,Fin.addCases_left,Fin.addCases_left,Fin.addCases_left]
    split
    next hj=>
     rw[coeff_derivative]
     intro hn
     have h:=hc _ (left_ne_zero_of_mul hn)
     have ht:=(le_rootMultiplicity_iff hn).mpr
      (dvd_mul_of_dvd_left (pow_rootMultiplicity_dvd _ α) _)
     have:=hj.1
     omega
    exact fun hn=>(hn rfl).elim
   | right j=>
    rw[Fin.addCases_right,Fin.addCases_right,Fin.addCases_right,Fin.addCases_right]
    split
    next hj=>
     intro hn
     have h:=hc _ hn
     have:=hj.1
     omega
    exact fun hn=>(hn rfl).elim
 simp only[sum_add_distrib,←mul_sum]
 rw[slope hr,slope hs',slope hy]
 have he:2*(r*(r-1))+s*(s-1)+3*(y*(y-1))=6*load α β P:=
  triad_identity hs.1 hv.1 hv.2.1 hv.2.2 rfl rfl
 rw[←he]
 exact le_of_eq (by ring)
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
include K in
theorem load_bound(hi:Function.Injective pin)(hp:Irreducible P)
  (hd:0<P.natDegree)(hu:P.natDegree<2130706433)(D:ℕ)(msg:ι→k):
  (∑i,load (pin i) (msg i) P)+D*(P.natDegree*P.natDegree) ≤
   (P.natDegree+(P.natDegree-1))*height D P:=by
 have hn:=resultant_ne K hp hd hu
 have h₁:=sum_le_sum (s:=univ) fun i _=>
  (le_rootMultiplicity_iff hn).mpr (load_dvd hp hd (pin i) (msg i))
 exact(Nat.add_le_add_right (h₁.trans (Scalar7109.Discs.total hi hn)) _).trans (high hp.ne_zero rfl hd D)
end Aster71.Disc18.Triad18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18.Triad18
open Scalar7109.Discs Polynomial Finset
open scoped Classical
variable {k:Type} [Field k] {d D e:ℕ} {P:Biv k}
def lastRow (hd:0<d):Fin (d+(d-1)):=⟨d+(d-1)-1,by omega⟩
theorem topdiv (h:P.natDegree=d) (hd:0<d) (j:Fin (d+(d-1))):
  P.leadingCoeff∣sylvester P (derivative P) d (d-1) (lastRow hd) j:=by
 unfold sylvester
 rw[Matrix.of_apply]
 induction j using Fin.addCases with
 | left j=>
  rw[Fin.addCases_left]
  split
  next hj=>
   rw[coeff_derivative]
   by_cases he:(lastRow hd).val-j.val+1=P.natDegree
   · rw[he,coeff_natDegree]
     exact dvd_mul_right ..
   rw[coeff_eq_zero_of_natDegree_lt (by simp only[lastRow] at *;omega),zero_mul]
   exact dvd_zero _
  exact dvd_zero _
 | right j=>
  rw[Fin.addCases_right]
  split
  next hj=>
   by_cases he:(lastRow hd).val-j.val=P.natDegree
   · rw[he,coeff_natDegree]
   rw[coeff_eq_zero_of_natDegree_lt (by simp only[lastRow] at *;omega)]
   exact dvd_zero _
  exact dvd_zero _
theorem lc_dvd (P:Biv k) (hd:0<P.natDegree):
  P.leadingCoeff∣res P P.natDegree:=by
 unfold res resultant
 rw[Matrix.det_apply']
 refine dvd_sum fun σ _=>dvd_mul_of_dvd_right ?_ _
 obtain⟨j,hj⟩:=σ.surjective (lastRow hd)
 exact dvd_trans (show P.leadingCoeff ∣
   sylvester P (derivative P) P.natDegree (P.natDegree-1) (σ j) j by
    rw[hj];exact topdiv rfl hd j) (dvd_prod_of_mem _ (mem_univ j))
theorem lc_cost (hp:P≠0) (hd:P.natDegree=d) (hd':0<d)
  (he:height D P=D*d+e):
  (res P d).natDegree≤D*d*(d-1)+(2*d-2)*e+P.leadingCoeff.natDegree:=by
 let z₀:=height D P
 have hZ:D≤z₀:=by
  unfold z₀
  rw[he]
  exact(Nat.le_mul_of_pos_right _ hd').trans (Nat.le_add_right ..)
 have hle:∀i,P.coeff i≠0→(P.coeff i).natDegree+D*i≤z₀:=
  height_le.mp le_rfl
 have h₀:P.leadingCoeff.natDegree≤e:=by
  have h:=hle P.natDegree (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hp)
  rw[coeff_natDegree,hd] at h
  omega
 let r (i:Fin (d+(d-1))):=D*i.val
 let c (j:Fin (d+(d-1))):ℕ:=j.addCases
  (fun x:Fin d=>z₀-D+D*x.val) (fun x:Fin (d-1)=>z₀+D*x.val)
 have eq:(∑j,c j)+D*(d*d)=(d+(d-1))*z₀+∑i,r i:=by
  unfold c r
  rw[Fin.sum_univ_add,Fin.sum_univ_add]
  simp only[Fin.addCases_left,Fin.addCases_right,Fin.coe_castAdd,Fin.val_natAdd,
   Nat.mul_add,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  obtain⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hd'.ne'
  obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le hZ
  rw[hq,Nat.add_sub_cancel_left,Nat.succ_sub_one,Nat.succ_eq_add_one]
  ring
 let adj (i:Fin (d+(d-1))):=if i=lastRow hd' then e-P.leadingCoeff.natDegree else 0
 have cost (i:Fin (d+(d-1))) (j:ℕ) (hj:i=lastRow hd'→d≤j)
   (hl:P.coeff j≠0):(P.coeff j).natDegree+D*j+adj i≤z₀:=by
  unfold adj
  split
  next hi=>
   have heq:j=P.natDegree:=le_antisymm (le_natDegree_of_ne_zero hl) (hd.trans_le (hj hi))
   rw[heq,coeff_natDegree,hd]
   omega
  rw[add_zero]
  exact hle _ hl
 apply det_high (fun i=>r i+adj i) c
 · intro i j
   unfold sylvester r c
   rw[Matrix.of_apply]
   induction j using Fin.addCases with
   | left j=>
    rw[Fin.addCases_left,Fin.addCases_left]
    split
    next hj=>
     rw[coeff_derivative]
     intro hn
     have hc:=cost i _ (by intro h;subst i;unfold lastRow;simp;omega)
      (left_ne_zero_of_mul hn)
     refine(Nat.add_le_add_right (natDegree_mul_le ..) _).trans ?_
     rw[←Nat.cast_succ,natDegree_natCast,add_zero]
     rw[Nat.mul_succ,Nat.mul_sub] at hc
     have:=Nat.mul_le_mul_left D hj.1
     omega
    exact fun hn=>(hn rfl).elim
   | right j=>
    rw[Fin.addCases_right,Fin.addCases_right]
    split
    next hj=>
     intro hn
     have hc:=cost i _ (by intro h;subst i;unfold lastRow;simp;omega) hn
     rw[Nat.mul_sub] at hc
     have:=Nat.mul_le_mul_left D hj.1
     omega
    exact fun hn=>(hn rfl).elim
 have heq:(d+(d-1))*z₀=D*(d*d)+D*d*(d-1)+(2*d-2)*e+e:=by
  unfold z₀
  rw[he]
  obtain⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hd'.ne'
  rw[Nat.succ_sub_one,Nat.succ_eq_add_one,show 2*(d+1)-2=2*d by omega]
  ring
 have sum:(∑i,adj i)=e-P.leadingCoeff.natDegree:=by simp[adj]
 rw[sum_add_distrib,sum]
 omega
end Aster71.Disc18.Triad18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18.Triad18
open Scalar7109.Discs Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{d D e:ℕ}{P:Biv k}
theorem no_order(hp:Irreducible P)(hd:0<P.natDegree)(α β:k):
  level α β 2 P=P.natDegree→ rootMultiplicity α P.leadingCoeff=0:=by
 intro h
 by_contra! hh
 have hdv:C (Polynomial.X-C α)∣taylor (C β) P:=by
  apply(C_dvd_iff_dvd_coeff ..).mpr
  intro i
  by_cases he:(taylor (C β) P).coeff i=0
  · rw[he];exact dvd_zero _
  have hi:i≤P.natDegree:=by
   rw[←natDegree_taylor P (C β)]
   exact le_of_not_gt (fun h=>he (coeff_eq_zero_of_natDegree_lt h))
  have hx:=level_le he α 2
  by_cases hd':i=P.natDegree
  · have ht:(taylor (C β) P).coeff i=P.leadingCoeff:=by
     rw[hd',←natDegree_taylor P (C β),coeff_natDegree,leadingCoeff_taylor]
    rw[ht]
    have hz:=(le_rootMultiplicity_iff (a:=α) (n:=1) (leadingCoeff_ne_zero.mpr hp.ne_zero)).mp (by omega)
    rwa[pow_one] at hz
  have he':=(le_rootMultiplicity_iff (a:=α) (n:=1) he).mp (by omega)
  rwa[pow_one] at he'
 obtain⟨R,hR⟩:=hdv
 have hx:C (Polynomial.X-C α)∣P:=by
  refine⟨taylor (-C β) R,?_⟩
  have ht:=congrArg (taylor (-C β)) hR
  rwa[taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at ht
 have hh:=natDegree_eq_zero_of_isUnit ((isPrimitive_iff_isUnit_of_C_dvd.mp (prim hp hd)) _ hx)
 rw[natDegree_X_sub_C] at hh
 omega
theorem extra{α β:k}{r t y:ℕ}(hd:0<d)(hp:Irreducible P)
  (he:P.natDegree=d)(hy:y=level α β 2 P)(hr:r≤y)(ht:t≤y)
  (hu:y≤d)(j:Fin (d+(d-1)))
  (hn:sylvester (taylor (C β) P) (derivative (taylor (C β) P)) d (d-1) (lastRow hd) j≠0):
  2*row d r (lastRow hd)+row d t (lastRow hd)+3*row d y (lastRow hd)
   +6*rootMultiplicity α P.leadingCoeff ≤
   2*col d r j+col d t j+3*col d y j+
   6*rootMultiplicity α (sylvester (taylor (C β) P) (derivative (taylor (C β) P)) d (d-1)
    (lastRow hd) j)∨rootMultiplicity α P.leadingCoeff=0:=by
 by_cases h:y=d
 · right
   exact no_order hp (by omega) α β (by omega)
 left
 have hm:(taylor (C β) P).natDegree=d:=(natDegree_taylor ..).trans he
 have hy':=topdiv hm hd j
 rw[leadingCoeff_taylor] at hy'
 have hc:=(le_rootMultiplicity_iff (a:=α) hn).mpr ((pow_rootMultiplicity_dvd ..).trans hy')
 simp only[lastRow,row] at *
 omega
theorem order_adjust{α β:k}{r t y:ℕ}(hd:0<d)(hp:Irreducible P)
  (he:P.natDegree=d)(hy:y=level α β 2 P)(hr:r≤y)(ht:t≤y)
  (hu:y≤d)
  (hw:∀i j,sylvester (taylor (C β) P) (derivative (taylor (C β) P)) d (d-1) i j≠0 →
   2*row d r i+row d t i+3*row d y i≤
   2*col d r j+col d t j+3*col d y j+
   6*rootMultiplicity α (sylvester (taylor (C β) P) (derivative (taylor (C β) P)) d (d-1) i j))
  (hh:6*e+∑j,(2*col d r j+col d t j+3*col d y j) ≤
    ∑i,(2*row d r i+row d t i+3*row d y i)):
  (Polynomial.X-C α)^(e+rootMultiplicity α P.leadingCoeff)∣res (taylor (C β) P) d:=by
 let w (i:Fin (d+(d-1))):=if i=lastRow hd then 6*rootMultiplicity α P.leadingCoeff else 0
 refine order_six (A:=sylvester (taylor (C β) P) (derivative (taylor (C β) P)) d (d-1))
  (fun i=>2*row d r i+row d t i+3*row d y i+w i)
  (fun j=>2*col d r j+col d t j+3*col d y j) ?_ ?_
 · intro i j hn
   have hx:=hw i j hn
   unfold w
   split
   next hi=>
    subst i
    rcases extra hd hp he hy hr ht hu j hn with hh | hz
    · exact hh
    rw[hz,mul_zero,add_zero]
    exact hx
   rw[add_zero]
   exact hx
 have hs: ∑i,w i=6*rootMultiplicity α P.leadingCoeff:=by simp[w]
 conv_rhs=>rw[sum_add_distrib,hs]
 omega
theorem tight_dvd(hp:Irreducible P)(hd:0<P.natDegree)(α β:k):
  (Polynomial.X-C α)^(load α β P+rootMultiplicity α P.leadingCoeff)∣res P P.natDegree:=by
 let d:=P.natDegree
 let x:=level α β 1 P
 let y:=level α β 2 P
 let q:=mid α β P
 let r:=3*x-q
 let s:=2*q-3*y
 have hv:x+y≤q∧q≤3*x∧q≤2*y:=mid_shape hp.ne_zero α β
 have hs:x≤y∧y≤2*x:=level_shape hp.ne_zero α β
 have hy:y≤d:=level_cap hp hd α β
 have hr:r≤d:=by unfold r;omega
 have hs':s≤d:=by unfold s;omega
 have hc (i:ℕ) (h:(taylor (C β) P).coeff i≠0):
   2*(r-i)+(s-i)+3*(y-i)≤6*rootMultiplicity α ((taylor (C β) P).coeff i):=by
  have h₁:x≤1*rootMultiplicity α ((taylor (C β) P).coeff i)+i:=level_le h α 1
  have h₂:y≤2*rootMultiplicity α ((taylor (C β) P).coeff i)+i:=level_le h α 2
  have h₃:q≤3*rootMultiplicity α ((taylor (C β) P).coeff i)+2*i:=mid_le h α
  unfold r s
  omega
 rw[←Scalar7109.Discs.move (P:=P) rfl (C β)]
 refine order_adjust (r:=r) (t:=s) hd hp rfl (show y=level α β 2 P from rfl)
  (by unfold r;omega) (by unfold s;omega) hy ?_ ?_
 · intro i j
   unfold sylvester row col
   rw[Matrix.of_apply]
   induction j using Fin.addCases with
   | left j=>
    rw[Fin.addCases_left,Fin.addCases_left,Fin.addCases_left,Fin.addCases_left]
    split
    next hj=>
     rw[coeff_derivative]
     intro hn
     have h:=hc _ (left_ne_zero_of_mul hn)
     have ht:=(le_rootMultiplicity_iff hn).mpr
      (dvd_mul_of_dvd_left (pow_rootMultiplicity_dvd _ α) _)
     have:=hj.1
     omega
    exact fun hn=>(hn rfl).elim
   | right j=>
    rw[Fin.addCases_right,Fin.addCases_right,Fin.addCases_right,Fin.addCases_right]
    split
    next hj=>
     intro hn
     have h:=hc _ hn
     have:=hj.1
     omega
    exact fun hn=>(hn rfl).elim
 simp only[sum_add_distrib,←mul_sum]
 rw[slope hr,slope hs',slope hy]
 have he:2*(r*(r-1))+s*(s-1)+3*(y*(y-1))=6*load α β P:=
  triad_identity hs.1 hv.1 hv.2.1 hv.2.2 rfl rfl
 rw[←he]
 exact le_of_eq (by ring)
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
include K in
theorem disc_bound(hi:Function.Injective pin)(hp:Irreducible P)
  (hd:0<P.natDegree)(hu:P.natDegree<2130706433)
  (he:height D P=D*P.natDegree+e)(msg:ι→k):
  (∑i,load (pin i) (msg i) P)≤D*P.natDegree*(P.natDegree-1)+(2*P.natDegree-2)*e:=by
 have hn:=resultant_ne K hp hd hu
 have h:=lc_cost hp.ne_zero rfl hd he
 obtain⟨G,hG⟩:=lc_dvd P hd
 rw[hG] at hn h
 rw[natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at h
 have hw (i:ι):load (pin i) (msg i) P≤rootMultiplicity (pin i) G:=by
  have hh:=tight_dvd hp hd (pin i) (msg i)
  rw[hG] at hh
  have hs:=(le_rootMultiplicity_iff hn).mpr hh
  rw[rootMultiplicity_mul hn] at hs
  omega
 exact(sum_le_sum (s:=univ) (fun i _=>hw i)).trans
  ((Scalar7109.Discs.total hi (right_ne_zero_of_mul hn)).trans (by omega))
end Aster71.Disc18.Triad18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18.Hexa18
open Triad18
open Scalar7109.Discs Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n d r s D z₀ e x y q i:ℕ}
 {P Q:Biv k}{α β:k}
def narrow(α β:k)(P:Biv k):=
 sInf {n:ℕ | ∃i,(taylor (C β) P).coeff i≠0 ∧
  n=4*rootMultiplicity α ((taylor (C β) P).coeff i)+3*i}
theorem narrow_le(h:(taylor (C β) P).coeff i≠0)(α:k):
  narrow α β P≤4*rootMultiplicity α ((taylor (C β) P).coeff i)+3*i:=
 Nat.sInf_le ⟨i,h,rfl⟩
theorem narrow_attain(hp:P≠0)(α β:k):
  ∃i,(taylor (C β) P).coeff i≠0 ∧
   narrow α β P=4*rootMultiplicity α ((taylor (C β) P).coeff i)+3*i:=by
 have hi:(taylor (C β) P).coeff (taylor (C β) P).natDegree≠0:=by
  rw[coeff_natDegree,leadingCoeff_taylor]
  exact leadingCoeff_ne_zero.mpr hp
 apply Nat.sInf_mem (s:={n:ℕ | ∃i,(taylor (C β) P).coeff i≠0 ∧
  n=4*rootMultiplicity α ((taylor (C β) P).coeff i)+3*i})
 exact⟨_,_,hi,rfl⟩
theorem narrow_mul(hp:P≠0)(hq:Q≠0)(α β:k):
  narrow α β (P*Q)≤narrow α β P+narrow α β Q:=by
 obtain⟨i,hi,he⟩:=narrow_attain hp α β
 obtain⟨j,hj,hf⟩:=narrow_attain hq α β
 have hl:low (localGauge α 4) 3 (taylor (C β) P*taylor (C β) Q)
   (narrow α β (P*Q)):=by
  rw[←taylor_mul]
  intro b hb
  simp only[localGauge]
  exact_mod_cast narrow_le hb α
 have hx:=split_low _ _ hl i j hi hj
 simp only[localGauge] at hx
 omega
theorem shape(hp:P≠0)(α β:k):
  let x:=level α β 1 P
  let y:=level α β 2 P
  let q:=mid α β P
  let t:=level α β 3 P
  let s:=narrow α β P
  let z:=level α β 4 P
  x+q≤s∧s≤4*x∧s+y≤2*q∧y≤t∧q+t≤3*y∧t≤z∧z+y≤2*t:=by
 obtain⟨i,hi,he⟩:=attained hp α β 1
 obtain⟨j,hj,hf⟩:=attained hp α β 2
 obtain⟨r,hr,hg⟩:=mid_attain hp α β
 obtain⟨s,hs,hh⟩:=narrow_attain hp α β
 obtain⟨l,hl,hm⟩:=attained hp α β 3
 obtain⟨v,hv,hn⟩:=attained hp α β 4
 have:=level_le hs α 1
 have:=mid_le hs α
 have:=narrow_le hi α
 have:=narrow_le hr α
 have:=level_le hr α 2
 have:=level_le hl α 2
 have:=level_le hl α 4
 have:=mid_le hj α
 have:=level_le hj α 3
 have:=level_le hv α 3
 dsimp only
 omega
theorem full_cap(hp:Irreducible P)(hd:0<P.natDegree)(α β:k):
  level α β 4 P≤P.natDegree:=by
 by_contra! h
 have hdv:C (Polynomial.X-C α)∣taylor (C β) P:=by
  apply(C_dvd_iff_dvd_coeff ..).mpr
  intro i
  by_cases he:(taylor (C β) P).coeff i=0
  · rw[he];exact dvd_zero _
  have hi:i≤P.natDegree:=by
   rw[←natDegree_taylor P (C β)]
   exact le_of_not_gt (fun h=>he (coeff_eq_zero_of_natDegree_lt h))
  have hx:=level_le he α 4
  have he':=(le_rootMultiplicity_iff (a:=α) (n:=1) he).mp (by omega)
  rwa[pow_one] at he'
 obtain⟨R,hR⟩:=hdv
 have hx:C (Polynomial.X-C α)∣P:=by
  refine⟨taylor (-C β) R,?_⟩
  have ht:=congrArg (taylor (-C β)) hR
  rwa[taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at ht
 have hh:=natDegree_eq_zero_of_isUnit ((isPrimitive_iff_isUnit_of_C_dvd.mp (prim hp hd)) _ hx)
 rw[natDegree_X_sub_C] at hh
 omega
theorem root_clear(hp:Irreducible P)(hd:0<P.natDegree)(α β:k):
  level α β 4 P=P.natDegree→ rootMultiplicity α P.leadingCoeff=0:=by
 intro h
 by_contra! hh
 have hdv:C (Polynomial.X-C α)∣taylor (C β) P:=by
  apply(C_dvd_iff_dvd_coeff ..).mpr
  intro i
  by_cases he:(taylor (C β) P).coeff i=0
  · rw[he];exact dvd_zero _
  have hi:i≤P.natDegree:=by
   rw[←natDegree_taylor P (C β)]
   exact le_of_not_gt (fun h=>he (coeff_eq_zero_of_natDegree_lt h))
  have hx:=level_le he α 4
  by_cases hd':i=P.natDegree
  · have ht:(taylor (C β) P).coeff i=P.leadingCoeff:=by
     rw[hd',←natDegree_taylor P (C β),coeff_natDegree,leadingCoeff_taylor]
    rw[ht]
    have hz:=(le_rootMultiplicity_iff (a:=α) (n:=1) (leadingCoeff_ne_zero.mpr hp.ne_zero)).mp (by omega)
    rwa[pow_one] at hz
  have he':=(le_rootMultiplicity_iff (a:=α) (n:=1) he).mp (by omega)
  rwa[pow_one] at he'
 obtain⟨R,hR⟩:=hdv
 have hx:C (Polynomial.X-C α)∣P:=by
  refine⟨taylor (-C β) R,?_⟩
  have ht:=congrArg (taylor (-C β)) hR
  rwa[taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at ht
 have hh:=natDegree_eq_zero_of_isUnit ((isPrimitive_iff_isUnit_of_C_dvd.mp (prim hp hd)) _ hx)
 rw[natDegree_X_sub_C] at hh
 omega
theorem order_twelve{A:Matrix (Fin n) (Fin n) (Polynomial k)}
  (u v:Fin n→ℕ)
  (hw:∀i j,A i j≠0→u i≤v j+12*rootMultiplicity α (A i j))
  (hh:12*e+∑j,v j≤ ∑i,u i):
  (Polynomial.X-C α)^e∣A.det:=by
 rw[Matrix.det_apply']
 refine dvd_sum fun σ _=>dvd_mul_of_dvd_right ?_ _
 by_cases hz: ∏j,A (σ j) j=0
 · rw[hz];exact dvd_zero _
 have h:=sum_le_sum (s:=univ) (fun j hj=>hw (σ j) j (fun he=>hz (prod_eq_zero hj he)))
 rw[Equiv.sum_comp σ u,sum_add_distrib,←mul_sum] at h
 refine(pow_dvd_pow _ (by omega:e≤∑j,rootMultiplicity α (A (σ j) j))).trans ?_
 rw[←prod_pow_eq_pow_sum]
 exact prod_dvd_prod_of_dvd _ _ (fun j _=>pow_rootMultiplicity_dvd _ _)
def density(x y q t s z:ℕ):=
 Triad18.density x y q+(s-(x+q))^2+(t-y)^2+(z-t)^2
def load(α β:k)(P:Biv k):=
 density (level α β 1 P) (level α β 2 P) (mid α β P)
  (level α β 3 P) (narrow α β P) (level α β 4 P)
end Aster71.Disc18.Hexa18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18.Hexa18
open Triad18 Scalar7109.Discs Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n d D e i j x y q t s z:ℕ}
 {P:Biv k}{α β:k}
private theorem square(r:ℕ):r*(r-1)+r=r*r:=by
 cases r with
 | zero=>rfl
 | succ r=>rw[Nat.succ_sub_one];ring
private theorem splitA(a v:ℕ):
  3*(a*(a-1))+(a+4*v)*(a+4*v-1)=4*((a+v)*(a+v-1))+12*v^2:=by
 nlinarith only[square a,square (a+4*v),square (a+v)]
private theorem splitB(a v:ℕ):
  2*(a*(a-1))+4*((a+3*v)*(a+3*v-1))=6*((a+2*v)*(a+2*v-1))+12*v^2:=by
 nlinarith only[square a,square (a+3*v),square (a+2*v)]
theorem full_identity(h:x≤y)(h₀:x+y≤q)
  (h₁:q≤3*x)(h₂:q≤2*y)(h₃:x+q≤s)
  (h₄:s≤4*x)(h₅:s+y≤2*q)(h₆:y≤t)
  (h₇:q+t≤3*y)(h₈:t≤z)(h₉:z+y≤2*t)
  (a b c d f g:ℕ)(ha:a=4*x-s)(hb:b=3*s-4*q)
  (hc:c=2*q-3*y)(hd:d=3*y-2*t)(hf:f=4*t-3*z)(hg:g=z):
  3*(a*(a-1))+b*(b-1)+2*(c*(c-1))+2*(d*(d-1))+f*(f-1)+3*(g*(g-1))=
   12*density x y q t s z:=by
 have ha':=splitA a (s-(x+q))
 rw[show a+4*(s-(x+q))=b by omega,show a+(s-(x+q))=3*x-q by omega] at ha'
 have hb':=splitB d (t-y)
 rw[show d+3*(t-y)=t by omega,show d+2*(t-y)=y by omega] at hb'
 have hv (a v:ℕ):
   a*(a-1)+3*((a+4*v)*(a+4*v-1))=4*((a+3*v)*(a+3*v-1))+12*v^2:=by
  nlinarith only[square a,square (a+4*v),square (a+3*v)]
 have hc':=hv f (z-t)
 rw[show f+4*(z-t)=g by omega,show f+3*(z-t)=t by omega] at hc'
 have ht:=triad_identity h h₀ h₁ h₂ rfl hc
 unfold density
 omega
def mix(a b c d f g:ℕ):=3*a+b+2*c+2*d+f+3*g
theorem trimmed(i a b c d f g u:ℕ)
  (h₀:a≤b)(h₁:b≤c)(h₂:c≤d)(h₃:d≤f)(h₄:f≤g)
  (h₅:3*a+b+2*c+2*d+f+3*g≤12*(u+i))
  (h₆:b+2*c+2*d+f+3*g≤12*u+9*i)
  (h₇:2*c+2*d+f+3*g≤12*u+8*i)
  (h₈:2*d+f+3*g≤12*u+6*i)
  (h₉:f+3*g≤12*u+4*i)
  (h₁₀:3*g≤12*u+3*i):
  mix (a-i) (b-i) (c-i) (d-i) (f-i) (g-i)≤12*u:=by
 unfold mix
 omega
end Aster71.Disc18.Hexa18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18.Hexa18
open Triad18 Scalar7109.Discs Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n d D e i j x y q t s z:ℕ}
 {P:Biv k}{α β:k}
theorem mix_steps(a b c f g h s i j:ℕ)
  (hi:j≤ i)(hs:mix (a-(i-j+s)) (b-(i-j+s)) (c-(i-j+s))
   (f-(i-j+s)) (g-(i-j+s)) (h-(i-j+s))≤12*x):
  mix (2*a-1-i) (2*b-1-i) (2*c-1-i) (2*f-1-i) (2*g-1-i) (2*h-1-i) ≤
   mix (a+s-1-j) (b+s-1-j) (c+s-1-j) (f+s-1-j) (g+s-1-j) (h+s-1-j)+12*x:=by
 have unit (a:ℕ):2*a-1-i≤a+s-1-j+(a-(i-j+s)):=by omega
 have:=unit a
 have:=unit b
 have:=unit c
 have:=unit f
 have:=unit g
 have:=unit h
 unfold mix at hs ⊢
 omega
theorem mix_last(a b c f g h:ℕ)(h0:0<d)(ha:a≤h)(hb:b≤h)
  (hc:c≤h)(hf:f≤h)(hg:g≤h)(hh:h<d):
  mix (row d a (lastRow h0)) (row d b (lastRow h0)) (row d c (lastRow h0))
   (row d f (lastRow h0)) (row d g (lastRow h0)) (row d h (lastRow h0))=0:=by
 have hz (i:ℕ) (hi:i≤h):row d i (lastRow h0)=0:=by
  simp only[row,lastRow];omega
 rw[hz a ha,hz b hb,hz c hc,hz f hf,hz g hg,hz h le_rfl]
 rfl
theorem full_dvd(hp:Irreducible P)(hd:0<P.natDegree)(α β:k):
  (Polynomial.X-C α)^(load α β P+rootMultiplicity α P.leadingCoeff)∣res P P.natDegree:=by
 let d:=P.natDegree
 let x:=level α β 1 P
 let y:=level α β 2 P
 let q:=mid α β P
 let t:=level α β 3 P
 let s:=narrow α β P
 let z:=level α β 4 P
 let a:=4*x-s
 let b:=3*s-4*q
 let c:=2*q-3*y
 let f:=3*y-2*t
 let g:=4*t-3*z
 have hv:x+y≤q∧q≤3*x∧q≤2*y:=mid_shape hp.ne_zero α β
 have hs:x≤y∧y≤2*x:=level_shape hp.ne_zero α β
 have hk:x+q≤s∧s≤4*x∧s+y≤2*q∧y≤t∧q+t≤3*y∧t≤z∧z+y≤2*t:=
  shape hp.ne_zero α β
 have hz:z≤d:=full_cap hp hd α β
 have ha:a+s=4*x:=by unfold a;omega
 have hb:b+4*q=3*s:=by unfold b;omega
 have hc:c+3*y=2*q:=by unfold c;omega
 have hf:f+2*t=3*y:=by unfold f;omega
 have hg:g+3*z=4*t:=by unfold g;omega
 have step (i:ℕ) (h:(taylor (C β) P).coeff i≠0):
   mix (a-i) (b-i) (c-i) (f-i) (g-i) (z-i)
    ≤12*rootMultiplicity α ((taylor (C β) P).coeff i):=by
  have:=level_le h α 1
  have:=level_le h α 2
  have:=mid_le h α
  have:=narrow_le h α
  have:=level_le h α 3
  have:=level_le h α 4
  apply trimmed<;>omega
 let U i:=mix (row d a i) (row d b i) (row d c i) (row d f i) (row d g i) (row d z i)
 let V j:=mix (col d a j) (col d b j) (col d c j) (col d f j) (col d g j) (col d z j)
 let A:=sylvester (taylor (C β) P) (derivative (taylor (C β) P)) d (d-1)
 have ordinary (i j) (hn:A i j≠0):
   U i≤V j+12*rootMultiplicity α (A i j):=by
  unfold A sylvester at hn ⊢
  rw[Matrix.of_apply] at hn ⊢
  unfold U V row col
  induction j using Fin.addCases with
  | left j=>
   simp only[Fin.addCases_left] at hn ⊢
   split at hn
   next hj=>
    rw[if_pos hj]
    rw[coeff_derivative] at hn ⊢
    have h:=step _ (left_ne_zero_of_mul hn)
    have ht:=(le_rootMultiplicity_iff hn).mpr
     (dvd_mul_of_dvd_left (pow_rootMultiplicity_dvd _ α) _)
    have hw:=mix_steps a b c f g z 1 i.val j.val hj.1 h
    simp only[Nat.add_sub_cancel] at hw
    exact hw.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _)
   exact(hn rfl).elim
  | right j=>
   simp only[Fin.addCases_right] at hn ⊢
   split at hn
   next hj=>
    rw[if_pos hj]
    exact mix_steps a b c f g z 0 i.val j.val hj.1 (step _ hn)
   exact(hn rfl).elim
 let w (i:Fin (d+(d-1))):=if i=lastRow hd then 12*rootMultiplicity α P.leadingCoeff else 0
 rw[←Scalar7109.Discs.move (P:=P) rfl (C β)]
 refine order_twelve (A:=A) (fun i=>U i+w i) V ?_ ?_
 · intro i j hn
   have ho:=ordinary i j hn
   unfold w
   split
   next hi=>
    subst i
    by_cases he:z=d
    · rw[root_clear hp hd α β he,mul_zero,add_zero]
      exact ho
    have hu:U (lastRow hd)=0:=
     mix_last a b c f g z hd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hm:(taylor (C β) P).natDegree=d:=natDegree_taylor ..
    have ht:=topdiv hm hd j
    rw[leadingCoeff_taylor] at ht
    have he':=(le_rootMultiplicity_iff (a:=α) hn).mpr ((pow_rootMultiplicity_dvd ..).trans ht)
    rw[hu,zero_add]
    exact(Nat.mul_le_mul_left _ he').trans (Nat.le_add_left ..)
   rw[add_zero]
   exact ho
 have ht: ∑i,w i=12*rootMultiplicity α P.leadingCoeff:=by simp[w]
 conv_rhs=>rw[sum_add_distrib,ht]
 unfold U V mix
 simp only[sum_add_distrib,←mul_sum]
 rw[slope (by omega:a≤d),slope (by omega:b≤d),slope (by omega:c≤d),
  slope (by omega:f≤d),slope (by omega:g≤d),slope hz]
 have he:3*(a*(a-1))+b*(b-1)+2*(c*(c-1))+2*(f*(f-1))+g*(g-1)+3*(z*(z-1))=
   12*load α β P:=full_identity hs.1 hv.1 hv.2.1 hv.2.2 hk.1 hk.2.1 hk.2.2.1
  hk.2.2.2.1 hk.2.2.2.2.1 hk.2.2.2.2.2.1 hk.2.2.2.2.2.2 a b c f g z rfl rfl rfl rfl rfl rfl
 omega
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
include K in
theorem six_bound(hi:Function.Injective pin)(hp:Irreducible P)
  (hd:0<P.natDegree)(hu:P.natDegree<2130706433)
  (he:height D P=D*P.natDegree+e)(msg:ι→k):
  (∑i,load (pin i) (msg i) P)≤D*P.natDegree*(P.natDegree-1)+(2*P.natDegree-2)*e:=by
 have hn:=resultant_ne K hp hd hu
 have h:=lc_cost hp.ne_zero rfl hd he
 obtain⟨G,hG⟩:=lc_dvd P hd
 rw[hG] at hn h
 rw[natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at h
 have hw (i:ι):load (pin i) (msg i) P≤rootMultiplicity (pin i) G:=by
  have hh:=full_dvd hp hd (pin i) (msg i)
  rw[hG] at hh
  have hs:=(le_rootMultiplicity_iff hn).mpr hh
  rw[rootMultiplicity_mul hn] at hs
  omega
 exact(sum_le_sum (s:=univ) (fun i _=>hw i)).trans
  ((Scalar7109.Discs.total hi (right_ne_zero_of_mul hn)).trans (by omega))
end Aster71.Disc18.Hexa18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18
open Scalar7109.Discs Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{P Q:Biv k}
 {D d a b n c u v w z:ℕ}{ι:Type} [Fintype ι]{pin msg:ι→k}
def dues(pin msg:ι→k)(a b:ℕ)(P:Biv k):ℕ:=
 ∑i,(a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P)
theorem dues_mul(hp:P≠0)(hq:Q≠0)(pin msg:ι→k)(a b:ℕ):
  dues pin msg a b (P*Q)≤dues pin msg a b P+dues pin msg a b Q:=by
 unfold dues
 rw[←sum_add_distrib]
 apply sum_le_sum
 intro i _
 have h₁:=Nat.mul_le_mul_left a (level_mul hp hq (pin i) (msg i) 1)
 have h₂:=Nat.mul_le_mul_left b (level_mul hp hq (pin i) (msg i) 2)
 rw[mul_add] at h₁ h₂
 omega
theorem dues_scalar(hi:Function.Injective pin)(hp:P≠0)(hd:P.natDegree=0)
  (hcost:a+2*b≤w)(D:ℕ)(msg:ι→k):
  dues pin msg a b P≤w*height D P:=by
 have hh (i:ι):a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P ≤
   w*rootMultiplicity (pin i) P.leadingCoeff:=by
  let T:=taylor (C (msg i)) P
  have hc:T.coeff T.natDegree=P.leadingCoeff:=by rw[coeff_natDegree];exact leadingCoeff_taylor ..
  have ht:T.coeff T.natDegree≠0:=by rw[hc];exact leadingCoeff_ne_zero.mpr hp
  have h₁:=level_le ht (pin i) 1
  have h₂:=level_le ht (pin i) 2
  have he:T.natDegree=0:=(natDegree_taylor ..).trans hd
  rw[hc,he,add_zero,one_mul] at h₁
  rw[hc,he,add_zero] at h₂
  refine(Nat.add_le_add (Nat.mul_le_mul_left a h₁) (Nat.mul_le_mul_left b h₂)).trans ?_
  rw[←mul_assoc b,mul_comm b 2,←add_mul]
  exact Nat.mul_le_mul_right _ hcost
 have hz:=sum_le_sum (s:=univ) (fun i _=>hh i)
 rw[←mul_sum] at hz
 refine hz.trans (Nat.mul_le_mul_left _ ((Scalar7109.Discs.total hi
  (leadingCoeff_ne_zero.mpr hp)).trans ?_))
 have hl:P.coeff P.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hp
 have hs:=(height_le.mp (show height D P≤height D P from le_rfl)) _ hl
 rwa[coeff_natDegree,hd,mul_zero,add_zero] at hs
/-- A rational slope for the supporting line on irreducibles of degree d. -/
def Rate(D d a b w c u v z:ℕ):Prop:=
 0<z∧u*(d+(d-1))≤z*w ∧
 u*(D*d*(d-1))+262144*v≤z*(c*d) ∧
 ∀x∈range (d+1), ∀y∈range (d+1),x≤y→y≤2*x →
  z*(a*x+b*y)≤u*(x*(x-1)+(y-x)^2)+v
instance (D d a b w c u v z:ℕ):Decidable (Rate D d a b w c u v z):=by
 unfold Rate
 infer_instance
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
include K in
theorem due_rate(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:Irreducible P)(hd:0<P.natDegree)(hu:P.natDegree<2130706433)
  (hr:Rate D P.natDegree a b w c u v z)(msg:ι→k):
  dues pin msg a b P+w*(D*P.natDegree)≤w*height D P+c*P.natDegree:=by
 let d:=P.natDegree
 have ht:=energy_bound K hi hp hd hu D msg
 obtain⟨e,he⟩:=Nat.exists_eq_add_of_le (height_floor hp.ne_zero D)
 have hh:(∑i,energy (pin i) (msg i) P)≤D*d*(d-1)+(d+(d-1))*e:=by
  rw[he] at ht
  change _≤D*P.natDegree*(P.natDegree-1)+(P.natDegree+(P.natDegree-1))*e
  rw[mul_add] at ht
  have heq:(P.natDegree+(P.natDegree-1))*(D*P.natDegree)=
    D*(P.natDegree*P.natDegree)+D*P.natDegree*(P.natDegree-1):=by ring
  rw[heq] at ht
  omega
 obtain⟨hz,h₁,h₂,h₃⟩:=hr
 have cell (i:ι):
   z*(a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P) ≤
   u*energy (pin i) (msg i) P+v:=by
  have hs:=level_shape hp.ne_zero (pin i) (msg i)
  have hy:=level_cap hp hd (pin i) (msg i)
  exact h₃ _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega)) hs.1 hs.2
 have budget:=sum_le_sum (s:=univ) (fun i _=>cell i)
 rw[sum_add_distrib,←mul_sum,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at budget
 have hl:dues pin msg a b P≤w*e+c*d:=by
  apply le_of_mul_le_mul_left _ hz
  have hv:=Nat.mul_le_mul_left u hh
  rw[mul_add,←mul_assoc u (d+(d-1))] at hv
  have hc':=Nat.mul_le_mul_right e h₁
  rw[mul_add,←mul_assoc z w]
  unfold dues d at *
  omega
 rw[he,mul_add]
 unfold d at hl
 omega
structure AffineData(pin msg:ι→k) (D M:ℕ):Prop where
 test:∀(P:Biv k),P≠0→ P.natDegree=1 →
  ∃f:Polynomial k,f.natDegree≤D∧tr P f≠0 ∧
   M≤(∑i,if f.eval (pin i)=msg i then 1 else 0:ℕ)
variable{M:ℕ}
theorem AffineData.of_two{f g:Polynomial k}(hne:f≠g)
  (hf:f.natDegree≤D)(hg:g.natDegree≤D)
  (hf':M≤(∑i,if f.eval (pin i)=msg i then 1 else 0:ℕ))
  (hg':M≤(∑i,if g.eval (pin i)=msg i then 1 else 0:ℕ)):
  AffineData pin msg D M:=by
 constructor
 intro P hp hd
 by_cases ha:tr P f≠0
 · exact⟨f,hf,ha,hf'⟩
 refine⟨g,hg,?_,hg'⟩
 intro hb
 have he:=(not_not.mp ha).trans hb.symm
 unfold tr at he
 rw[hd,Nat.cast_one,one_mul] at he
 exact hne (mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hp) (add_left_cancel he))
theorem AffineData.linear(h:AffineData pin msg D M)(hi:Function.Injective pin)
  (hc:Fintype.card ι=262144)(hp:Irreducible P)(hd:P.natDegree=1):
  (∑i,level (pin i) (msg i) 2 P)+M≤height D P+262144:=by
 obtain⟨f,hf,hn,hm⟩:=h.test P hp.ne_zero hd
 have hD:0<P.natDegree:=by omega
 have hdeg:(tr P f).natDegree≤height D P:=by
  have hh:=height_le.mp (show height D P≤height D P from le_rfl)
  have hl:=hh P.natDegree (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hp.ne_zero)
  rw[coeff_natDegree,hd,mul_one] at hl
  have hz:(P.coeff 0).natDegree≤height D P:=by
   by_cases h₀:P.coeff 0=0
   · simp[h₀]
   simpa only[mul_zero,add_zero] using hh 0 h₀
  unfold tr
  rw[hd,Nat.cast_one,one_mul,Nat.sub_self]
  exact(natDegree_add_le ..).trans (max_le hz
   ((natDegree_mul_le ..).trans ((Nat.add_le_add_left hf _).trans hl)))
 have hh (i:ι):level (pin i) (msg i) 2 P+(if f.eval (pin i)=msg i then 1 else 0:ℕ) ≤
  rootMultiplicity (pin i) (tr P f)+1:=by
  have hz:=level_cap hp hD (pin i) (msg i)
  by_cases hr:level (pin i) (msg i) 2 P=0
  · rw[hr];split<;>omega
  have he:=max_toll (α:=pin i) (β:=msg i) hD hn (by omega)
  unfold toll at he
  split_ifs at he ⊢<;>omega
 have ht:=sum_le_sum (s:=univ) fun i _=>hh i
 rw[sum_add_distrib,sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul] at ht
 have hz:=(Scalar7109.Discs.total hi hn).trans hdeg
 omega
structure Profile(D n a b w c:ℕ):Prop where
 char:n<2130706433
 constant:a+2*b≤w
 rate:∀d,2≤d→d≤n→ ∃u v z,Rate D d a b w c u v z
def LineCap(pin msg:ι→k)(D a b w c:ℕ)(P:Biv k):Prop:=
 ∀Q:Biv k,Q∣P→Irreducible Q→Q.natDegree=1 →
  dues pin msg a b Q+w*D≤w*height D Q+c
theorem AffineData.lineCap(h:AffineData pin msg D M)(hi:Function.Injective pin)
  (hc:Fintype.card ι=262144)(hw:a+b≤w)(hc':(a+b)*(262144-M+D)≤c)
  (P:Biv k):LineCap pin msg D a b w c P:=by
 intro Q _ hQ hD
 have hh (i:ι):a*level (pin i) (msg i) 1 Q+b*level (pin i) (msg i) 2 Q≤
   (a+b)*level (pin i) (msg i) 2 Q:=by
  rw[add_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (level_shape hQ.ne_zero _ _).1) _
 have ht:=sum_le_sum (s:=univ) fun i _=>hh i
 rw[←mul_sum] at ht
 have hz:=h.linear hi hc hQ hD
 obtain⟨e,he⟩:=Nat.exists_eq_add_of_le (height_floor hQ.ne_zero D)
 rw[hD,mul_one] at he
 have hh':(∑i,level (pin i) (msg i) 2 Q)≤262144-M+D+e:=by omega
 have ha:=Nat.mul_le_mul_left (a+b) hh'
 rw[mul_add] at ha
 have hb:=Nat.mul_le_mul_right e hw
 rw[he,mul_add]
 unfold dues
 omega
include K in
theorem aggregate(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (h:Profile D n a b w c)(hp:P≠0)(hdeg:P.natDegree≤n)
  (hl:LineCap pin msg D a b w c P):
  dues pin msg a b P+w*(D*P.natDegree)≤w*height D P+c*P.natDegree:=by
 induction P using WfDvdMonoid.induction_on_irreducible with
 | zero=>contradiction
 | unit G hu=>
  rw[natDegree_eq_zero_of_isUnit hu,mul_zero,mul_zero,mul_zero,add_zero,add_zero]
  exact dues_scalar hi hp (natDegree_eq_zero_of_isUnit hu) h.constant D msg
 | mul P G hP hG ih=>
  rw[natDegree_mul hG.ne_zero hP] at hdeg ⊢
  have hgp:dues pin msg a b G+w*(D*G.natDegree)≤w*height D G+c*G.natDegree:=by
   by_cases h₀:G.natDegree=0
   · rw[h₀,mul_zero,mul_zero,mul_zero,add_zero,add_zero]
     exact dues_scalar hi hG.ne_zero h₀ h.constant D msg
   by_cases h₁:G.natDegree=1
   · rw[h₁,mul_one,mul_one]
     exact hl G (dvd_mul_right ..) hG h₁
   obtain⟨u,v,z,hr⟩:=h.rate G.natDegree (by omega) (by omega)
   exact due_rate K hi hc hG (by omega) (lt_of_le_of_lt (by omega) h.char) hr msg
  have ht:=ih hP (by omega) (fun Q hq=>hl Q (dvd_mul_of_dvd_right hq _))
  have hh:=Nat.mul_le_mul_left w (height_mul hG.ne_zero hP D)
  rw[mul_add] at hh
  rw[mul_add D,mul_add w,mul_add c]
  have:=dues_mul hG.ne_zero hP pin msg a b
  omega
end Aster71.Disc18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18
open Scalar7109.Discs Polynomial Finset
open scoped Classical
open Aster71.Contact Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
variable{k:Type} [Field k]{H:Form k}{ν:Shape}
 {D d a b n c u v w z:ℕ}{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
def LocalLaw(pin msg:ι→k)(μ:ι→ℕ)(H:Form k)(ν:Shape)(u:ℕ):Prop:=
 ∀i,μ i≤ν.degree+level (pin i) (msg i) 1 (fiber H ν) ∧
  μ i+(u+2)/3≤ν.degree+level (pin i) (msg i) 2 (fiber H ν)
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
include K in
theorem total_rate(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (h:Profile D n a b w c)(hf:fiber H ν≠0)(hd:H.totalDegree≤n+ν.degree)
  (hl:LineCap pin msg D a b w c (fiber H ν))(hbc:w*D≤c)
  (hr:LocalLaw pin msg μ H ν u):
  (a+b)*(∑i,μ i)+b*((u+2)/3)*262144+w*(D*H.totalDegree)
   ≤ w*Raw.altitude D H+(a+b)*ν.degree*262144+c*(H.totalDegree-ν.degree):=by
 let P:=fiber H ν
 have hs (i:ι):(a+b)*μ i+b*((u+2)/3) ≤
   (a+b)*ν.degree+(a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P):=by
  have h₁:=Nat.mul_le_mul_left a (hr i).1
  have h₂:=Nat.mul_le_mul_left b (hr i).2
  rw[mul_add] at h₁
  rw[mul_add,mul_add] at h₂
  rw[add_mul,add_mul]
  unfold P
  omega
 have hj:=sum_le_sum (s:=univ) fun i _=>hs i
 rw[sum_add_distrib,sum_const,sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul,
   smul_eq_mul,←mul_sum,mul_comm 262144,mul_comm 262144] at hj
 have hdeg:=fiber_degree hf
 have hag:=aggregate K hi hc h hf (by omega) hl
 obtain⟨e,he⟩:=Nat.exists_eq_add_of_le hdeg
 have hfib:=Nat.mul_le_mul_left w (fiber_height hf D)
 rw[mul_add] at hfib
 have hb:=Nat.mul_le_mul_right e hbc
 have htot:H.totalDegree-ν.degree=(fiber H ν).natDegree+e:=by omega
 have hmul:w*(D*H.totalDegree)=w*(D*(fiber H ν).natDegree)+w*(D*ν.degree)+w*D*e:=by
  rw[he];ring
 rw[htot,hmul,mul_add c]
 unfold dues at hag
 unfold P at hj
 omega
variable[CharP k 2130706433]
theorem localLaw_of_precision(hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)
  (hH:Raw.index H=u)(hne:fiber H ν≠0)(hm:∀i,Precision (pin i) (msg i) H (μ i)):
  LocalLaw pin msg μ H ν u:=
 fun i=>Contact.Harvest.ner7 hu hν hw hH (fiber_coeff H ν) hne (hm i)
include K in
theorem fit_rate(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (h:Profile D n a b w c)(hdata:AffineData pin msg D 178295)
  (hwc:(a+b)*(83849+D)≤c)(hbc:w*D≤c)
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (hf:fiber H ν≠0)(hd:H.totalDegree≤n+ν.degree)
  (hm:∀i,Precision (pin i) (msg i) H (μ i)):
  (a+b)*(∑i,μ i)+b*((u+2)/3)*262144+w*(D*H.totalDegree)
   ≤ w*Raw.altitude D H+(a+b)*ν.degree*262144+c*(H.totalDegree-ν.degree):=by
 have hcost:=h.constant
 exact total_rate K hi hc h hf hd (hdata.lineCap hi hc (by omega) hwc _)
  hbc (localLaw_of_precision hu hν hw hH hf hm)
include K in
theorem six_rate(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (h:Profile D n a b w c)(hdata:AffineData pin msg D 178295)
  (hwc:(a+b)*(83849+D)≤c)(hbc:w*D≤c)
  (hH:Raw.index H=6)(hy:H.degreeOf 3=2)(hd:H.totalDegree≤n+2)
  (hm:∀i,Precision (pin i) (msg i) H (μ i)):
  (a+b)*(∑i,μ i)+b*2*262144+w*(D*H.totalDegree)
   ≤ w*Raw.altitude D H+(a+b)*2*262144+c*(H.totalDegree-2):=by
 obtain⟨ν,hν,hw,hd',hf⟩:=quadratic_six hH hy
 have hh:=fit_rate K hi hc h hdata hwc hbc (Or.inl rfl) hν hw hH hf (by omega) hm
 rwa[hd'] at hh
end Aster71.Disc18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18
open Scalar7109.Discs Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{P:Biv k}
 {D d a b n c u v w z:ℕ}{ι:Type} [Fintype ι]{pin msg:ι→k}
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
local notation "φ" => algebraMap (Polynomial k) K
def heel(P:Biv k):=(P.natDegree:Polynomial k)*P.leadingCoeff
def tip(P:Biv k):= -P.coeff (P.natDegree-1)
def centered(P:Biv k)(q:Polynomial k):=
 (∑i∈range P.natDegree,(P.natDegree:Polynomial k)*P.coeff i*q^i*heel P^(P.natDegree-1-i)) +
  q^P.natDegree
include K in
theorem heel_ne(hp:P≠0)(hd:0<P.natDegree)(hu:P.natDegree<2130706433):
  φ (heel P)≠0:=by
 rw[heel,map_mul,map_natCast]
 refine mul_ne_zero ?_ ?_
 · exact fun he=>hu.not_ge (Nat.le_of_dvd hd ((CharP.cast_eq_zero_iff K 2130706433 _).mp he))
 · exact map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective _ _) (mem_nonZeroDivisors_of_ne_zero
    (leadingCoeff_ne_zero.mpr hp))
include K in
theorem centered_eval(hn:φ (heel P)≠0)(q:Polynomial k):
  φ (centered P q)*φ P.leadingCoeff =
  eval (φ q/φ (heel P)) (P.map φ)*(φ (heel P))^P.natDegree:=by
 have hi:Function.Injective φ:=IsFractionRing.injective _ _
 rw[centered,map_add,map_sum,eval_eq_sum_range,natDegree_map_eq_of_injective hi,
  sum_range_succ,add_mul,add_mul,sum_mul,sum_mul]
 congr 1
 · apply sum_congr rfl
   intro i hi'
   rw[coeff_map,map_mul,map_mul,map_mul,map_pow,map_pow,div_pow]
   have hz:P.natDegree=i+1+(P.natDegree-1-i):=by have:=mem_range.mp hi';omega
   conv_rhs=>rhs;rw[hz,pow_add,pow_succ]
   field_simp
   conv_rhs=>rw[heel,map_mul]
   ring
 · rw[coeff_map,coeff_natDegree,map_pow,div_pow]
   field_simp
include K in
theorem centered_shift(hp:P≠0)(hd:0<P.natDegree)(hu:P.natDegree<2130706433)
  (β:Polynomial k):
  centered P (tip P)=centered (taylor β P) (tip P-β*heel P):=by
 have hn:=heel_ne K hp hd hu
 have he:heel (taylor β P)=heel P:=by rw[heel,natDegree_taylor,leadingCoeff_taylor,heel]
 have hn':φ (heel (taylor β P))≠0:=he.symm ▸ hn
 have hi:Function.Injective φ:=IsFractionRing.injective _ _
 have hl:φ P.leadingCoeff≠0:=map_ne_zero_iff _ hi |>.mpr (leadingCoeff_ne_zero.mpr hp)
 apply hi
 apply mul_right_cancel₀ hl
 have h:=centered_eval K hn' (tip P-β*heel P)
 rw[leadingCoeff_taylor,natDegree_taylor,map_taylor,taylor_eval,he,map_sub,map_mul] at h
 rw[centered_eval K hn,h]
 rw[show(φ (tip P)-φ β*φ (heel P))/φ (heel P)+φ β=φ (tip P)/φ (heel P) by field_simp;ring]
include K in
theorem centered_ne(hp:Irreducible P)(hd:2≤P.natDegree)
  (hu:P.natDegree<2130706433):centered P (tip P)≠0:=by
 have hn:=heel_ne K hp.ne_zero (by omega) hu
 have hi:Function.Injective φ:=IsFractionRing.injective _ _
 have hm:=((prim hp (by omega)).irreducible_iff_irreducible_map_fraction_map (K:=K)).mp hp
 have hr:=roots_eq_zero_of_irreducible_of_natDegree_ne_one hm (by
  rw[natDegree_map_eq_of_injective hi];omega)
 intro hz
 have he:=centered_eval K hn (tip P)
 rw[hz,map_zero,zero_mul] at he
 have hh:=(mem_roots hm.ne_zero).mpr ((mul_eq_zero.mp he.symm).resolve_right (pow_ne_zero _ hn))
 rw[hr] at hh
 exact(Multiset.notMem_zero _ hh)
def centerLoad(α β:k)(P:Biv k):=
 if level α β 2 P=P.natDegree then level α β 1 P else 0
include K in
theorem center_dvd(hp:Irreducible P)(hd:2≤P.natDegree)
  (hu:P.natDegree<2130706433)(α β:k):
  (Polynomial.X-C α)^centerLoad α β P∣centered P (tip P):=by
 unfold centerLoad
 split
 case isFalse=>rw[pow_zero];exact one_dvd _
 next h=>
  have hz:=level_shape hp.ne_zero α β
  have ht:Polynomial.X-C α∣tip P-C β*heel P:=by
   have he:(Polynomial.X-C α)^1∣(taylor (C β) P).coeff (P.natDegree-1):=
    level_dvd h.ge le_rfl (by omega)
   rw[tr_eq (by omega),pow_one] at he
   rw[show tip P-C β*heel P= -tr P (C β) by unfold tip tr heel;ring]
   exact dvd_neg.mpr he
  rw[centered_shift K hp.ne_zero (by omega) hu,centered,natDegree_taylor]
  apply dvd_add
  · apply dvd_sum
    intro i _
    apply dvd_mul_of_dvd_left
    have h₁:(Polynomial.X-C α)^(level α β 1 P-i)∣(taylor (C β) P).coeff i:=
     level_dvd h.ge le_rfl (by omega)
    exact(pow_dvd_pow _ (by omega:level α β 1 P≤level α β 1 P-i+i)).trans
     (by rw[pow_add];exact mul_dvd_mul (dvd_mul_of_dvd_right h₁ _) (pow_dvd_pow_of_dvd ht _))
  · exact(pow_dvd_pow _ (hz.1.trans_eq h)).trans (pow_dvd_pow_of_dvd ht _)
theorem center_degree(hd:2≤P.natDegree){e:ℕ}
  (he:height D P=D*P.natDegree+e):
  (centered P (tip P)).natDegree≤P.natDegree*(D+e):=by
 have hh:=height_le.mp he.le
 have hq:(tip P).natDegree≤D+e:=by
  rw[tip,natDegree_neg]
  by_cases hn:P.coeff (P.natDegree-1)=0
  · rw[hn,natDegree_zero];omega
  have ht:=hh _ hn
  rw[Nat.mul_sub,mul_one] at ht
  omega
 have hheel:(heel P).natDegree≤e:=by
  by_cases hn:P.leadingCoeff=0
  · rw[heel,hn,mul_zero,natDegree_zero];omega
  have hz:=hh P.natDegree (by rwa[coeff_natDegree])
  rw[coeff_natDegree] at hz
  rw[heel]
  apply natDegree_mul_le.trans
  rw[natDegree_natCast]
  omega
 rw[centered]
 refine natDegree_add_le .. |>.trans (max_le ?_ ?_)
 · apply natDegree_sum_le_of_forall_le
   intro i hi
   rw[mem_range] at hi
   by_cases hn:P.coeff i=0
   · simp[hn]
   have hv:=hh i hn
   have hv':((P.natDegree:Polynomial k)*P.coeff i).natDegree≤(P.coeff i).natDegree:=by
    apply natDegree_mul_le.trans
    rw[natDegree_natCast,zero_add]
   have hx:=Nat.add_le_add (Nat.mul_le_mul_left i hq)
    (Nat.mul_le_mul_left (P.natDegree-1-i) hheel)
   have h₁:=natDegree_mul_le (p:=(P.natDegree:Polynomial k)*P.coeff i) (q:=(tip P)^i)
   rw[natDegree_pow] at h₁
   apply natDegree_mul_le.trans
   rw[natDegree_pow]
   have h₂:i*(D+e)+(P.natDegree-1-i)*e+e=D*i+P.natDegree*e:=by
    have h₃:=congrArg (fun j=>j*e) (show i+(P.natDegree-1-i)+1=P.natDegree by omega)
    rw[add_mul,add_mul,one_mul] at h₃
    rw[mul_add,mul_comm i D]
    omega
   rw[mul_add,mul_comm P.natDegree D]
   omega
 · rw[natDegree_pow]
   exact Nat.mul_le_mul_left _ hq
include K in
theorem center_bound(hi:Function.Injective pin)(hp:Irreducible P)
  (hd:2≤P.natDegree)(hu:P.natDegree<2130706433){e:ℕ}
  (he:height D P=D*P.natDegree+e)(msg:ι→k):
  (∑i,centerLoad (pin i) (msg i) P)≤P.natDegree*(D+e):=by
 have hn:=centered_ne K hp hd hu
 have hs:=sum_le_sum (s:=univ) fun i _=>(le_rootMultiplicity_iff hn).mpr
  (center_dvd K hp hd hu (pin i) (msg i))
 exact hs.trans ((Scalar7109.Discs.total hi hn).trans (center_degree hd he))
end Aster71.Disc18
end
end
