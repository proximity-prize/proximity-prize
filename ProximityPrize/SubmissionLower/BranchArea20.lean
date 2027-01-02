import ProximityPrize.SubmissionLower.HarvestFiveStep18
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 55000000
set_option maxRecDepth 42000
section
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace aaa.bF1
open ce2.ce0 Polynomial Finset
open scoped Classical
variable {k:Type} [Field k] {n d r s D z₀ e x y:ℕ}
 {P Q:Biv k} {α β:k}
def height (D:ℕ) (P:Biv k):ℕ:=
 P.support.sup fun i=>(P.coeff i).natDegree+D*i
theorem height_le:height D P≤z₀↔ ∀i,P.coeff i≠0→(P.coeff i).natDegree+D*i≤z₀:=by
 simp only[height,Finset.sup_le_iff,mem_support_iff]
theorem cfV (h:P≠0) (D:ℕ):D*P.natDegree≤height D P:=by
 have h₁:P.coeff P.natDegree≠0:=by
  rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr h
 exact(Nat.le_add_left _ _).trans (height_le.mp le_rfl _ h₁)
theorem fQX (hp:P≠0) (hq:Q≠0) (D:ℕ):
  height D P+height D Q≤height D (P*Q):=by
 have h:low (fQY k) (-(D:ℤ)) (P*Q) (-(height D (P*Q):ℤ)):=by
  intro i hi
  have:=(height_le.mp le_rfl:∀i,(P*Q).coeff i≠0 →
   ((P*Q).coeff i).natDegree+D*i≤height D (P*Q)) i hi
  simp only[fQY,neg_mul]
  push_cast at *
  omega
 obtain⟨i,hi,he⟩:=P.support.exists_mem_eq_sup (Polynomial.support_nonempty.mpr hp)
  (fun i=>(P.coeff i).natDegree+D*i)
 obtain⟨j,hj,hf⟩:=Q.support.exists_mem_eq_sup (Polynomial.support_nonempty.mpr hq)
  (fun i=>(Q.coeff i).natDegree+D*i)
 have hs:=fQ1 _ _ h i j (mem_support_iff.mp hi) (mem_support_iff.mp hj)
 simp only[fQY,neg_mul] at hs
 unfold height at hs ⊢
 rw[he,hf]
 omega
/-- The Sylvester determinant consumes d² shifts of height D. -/
theorem high (hp:P≠0) (hd:P.natDegree=d) (hd':0<d) (D:ℕ):
  (res P d).natDegree+D*(d*d)≤(d+(d-1))*height D P:=by
 let z₀:=height D P
 have hz:D*d≤z₀:=hd ▸ cfV hp D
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
  apply fQS r c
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
theorem fQ2 {m:ℕ} (h:m≤n):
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
 rw[Nat.mul_add,Nat.mul_add,fQ2 h,fQ2 (show r-1≤d-1 by omega),
  fQ2 (show 2*r-1≤d+(d-1) by omega)]
 rcases r with _|r
 · decide
 rw[Nat.succ_sub_one,show 2*(r+1)-1=2*r+1 by omega]
 ring
theorem fQT {A:Matrix (Fin n) (Fin n) (Polynomial k)}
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
theorem fQW (h:x≤y) (h':y≤2*x):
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
theorem fQV (hp:Irreducible P) (hd:0<P.natDegree) (α β:k):
  (Polynomial.X-C α)^energy α β P∣res P P.natDegree:=by
 let d:=P.natDegree
 let x:=level α β 1 P
 let y:=level α β 2 P
 let r:=2*x-y
 have hs:x≤y∧y≤2*x:=dbR hp.ne_zero α β
 have hy:y≤d:=fQZ hp hd α β
 have hr:r≤d:=by unfold r;omega
 have hc (i:ℕ) (h:(taylor (C β) P).coeff i≠0):
   (r-i)+(y-i)≤2*rootMultiplicity α ((taylor (C β) P).coeff i):=by
  have h₁:x≤1*rootMultiplicity α ((taylor (C β) P).coeff i)+i:=db3 h α 1
  have h₂:y≤2*rootMultiplicity α ((taylor (C β) P).coeff i)+i:=db3 h α 2
  unfold r
  omega
 rw[←ce2.ce0.move (P:=P) rfl (C β)]
 unfold res
 refine fQT (fun i=>row d r i+row d y i) (fun j=>col d r j+col d y j) ?_ ?_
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
 have he:r*(r-1)+y*(y-1)=2*energy α β P:=fQW hs.1 hs.2
 rw[←he]
 exact le_of_eq (by ac_rfl)
variable (K:Type) [Field K] [Algebra (Polynomial k) K] [IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
local notation "φ" => algebraMap (Polynomial k) K
include K in
theorem fQ0 (hp:Irreducible P) (hd:0<P.natDegree)
  (hu:P.natDegree<2130706433):res P P.natDegree≠0:=by
 have hi:Function.Injective φ:=IsFractionRing.injective _ _
 have hm:=((prim hp hd).irreducible_iff_irreducible_map_fraction_map (K:=K)).mp hp
 have hc:=aaa.abm.aMP hm (by rw[natDegree_map_eq_of_injective hi];exact hu)
 intro he
 have hx:=aaa.abm.aNi hm.ne_zero (natDegree_derivative_le _) hc
 rw[derivative_map,natDegree_map_eq_of_injective hi,resultant_map_map] at hx
 exact hx (by unfold res at he;rw[he,map_zero])
variable {ι:Type} [Fintype ι] {pin msg:ι→k}
include K in
theorem fQU (hi:Function.Injective pin) (hp:Irreducible P)
  (hd:0<P.natDegree) (hu:P.natDegree<2130706433) (D:ℕ) (msg:ι→k):
  (∑i,energy (pin i) (msg i) P)+D*(P.natDegree*P.natDegree) ≤
   (P.natDegree+(P.natDegree-1))*height D P:=by
 have hn:=fQ0 K hp hd hu
 have h₁:=sum_le_sum (s:=univ) fun i _=>
  (le_rootMultiplicity_iff hn).mpr (fQV hp hd (pin i) (msg i))
 exact(Nat.add_le_add_right (h₁.trans (ce2.ce0.total hi hn)) _).trans (high hp.ne_zero rfl hd D)
end aaa.bF1
end
end
section
noncomputable section
namespace aaa.bF1
open ce2.ce0 Polynomial Finset
open scoped Classical
open aaa.adI abk.Geometry abk.agR abk.asb
open aeP Raw aae
variable{k:Type} [Field k]{H:ahI k}{ν:Shape}{u D:ℕ}
/-- The coefficient of a fixed derivative multi-index, keeping the zeroth coordinate. -/
def fiber(H:ahI k)(ν:Shape):Biv k:=
 ∑i∈range (H.totalDegree+1),Polynomial.monomial i
  (H.coeff (ν+Finsupp.single 0 i))
theorem fQ3(ν:Shape)(i:ℕ):
  (ν+Finsupp.single 0 i).degree=ν.degree+i:=by
 rw[adW,adW ν]
 simp[Finsupp.add_apply,Finsupp.single_apply]
 omega
theorem c2W(H:ahI k)(ν:Shape)(r:ℕ):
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
  rw[fQ3] at hh
  exact h (mem_range.mpr (by omega))
theorem dem(h:fiber H ν≠0):
  (fiber H ν).natDegree+ν.degree≤H.totalDegree:=by
 have hn:=leadingCoeff_ne_zero.mpr h
 rw[←coeff_natDegree,c2W] at hn
 have he:=MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)
 change (ν+Finsupp.single 0 (fiber H ν).natDegree).degree≤H.totalDegree at he
 rwa[fQ3,add_comm] at he
theorem fQ4(h:fiber H ν≠0)(D:ℕ):
  height D (fiber H ν)+D*ν.degree≤altitude D H:=by
 obtain⟨i,hi,he⟩:=(fiber H ν).support.exists_mem_eq_sup (Polynomial.support_nonempty.mpr h)
  (fun i=>((fiber H ν).coeff i).natDegree+D*i)
 unfold height
 rw[he,c2W]
 rw[Polynomial.mem_support_iff,c2W] at hi
 have hw:=Raw.af6 D H _ (MvPolynomial.mem_support_iff.mpr hi)
 rw[fQ3,Nat.mul_add] at hw
 omega
theorem erase_ne{x:Shape}(hx:x∈H.support):
  fiber H (x.erase 0)≠0:=by
 intro hz
 have h:=c2W H (x.erase 0) (x 0)
 rw[hz,coeff_zero,add_comm,Finsupp.single_add_erase] at h
 exact MvPolynomial.mem_support_iff.mp hx h.symm
theorem fQ5(hn:H≠0)(hi:Raw.index H=u):
  ∃ν:Shape,ν 0=0∧ord ν=u∧fiber H ν≠0:=by
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hn) ord
 have ht:ord x=u:=he.symm.trans hi
 refine⟨x.erase 0,Finsupp.erase_same ..,?_,erase_ne hx⟩
 simpa[ad8] using ht
theorem fQ6(hi:Raw.index H=6)(hy:H.degreeOf 3=2):
  ∃ν:Shape,ν 0=0∧ord ν=6∧ν.degree=2∧fiber H ν≠0:=by
 have hn:H≠0:=fun he=>by simp[he] at hy
 obtain⟨x,hx,hm⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hn)
  (fun x=>x 3)
 rw[MvPolynomial.degreeOf_eq_sup,hm] at hy
 have ht:ord x≤6:=(Finset.le_sup (f:=ord) hx).trans_eq hi
 rw[ad8] at ht
 refine⟨x.erase 0,Finsupp.erase_same ..,?_,?_,erase_ne hx⟩
 · simp[ad8];omega
 · simp[adW];omega
end aaa.bF1
end
end
section
noncomputable section
namespace aaa.bF1.c5K
open ce2.ce0 Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n d r s D z₀ e x y q i:ℕ}
 {P Q:Biv k}{α β:k}
def mid(α β:k)(P:Biv k):=
 sInf {n:ℕ | ∃i,(taylor (C β) P).coeff i≠0 ∧
  n=3*rootMultiplicity α ((taylor (C β) P).coeff i)+2*i}
theorem qsn(h:(taylor (C β) P).coeff i≠0)(α:k):
  mid α β P≤3*rootMultiplicity α ((taylor (C β) P).coeff i)+2*i:=
 Nat.sInf_le ⟨i,h,rfl⟩
theorem c5O(hp:P≠0)(α β:k):
  ∃i,(taylor (C β) P).coeff i≠0 ∧
   mid α β P=3*rootMultiplicity α ((taylor (C β) P).coeff i)+2*i:=by
 have hi:(taylor (C β) P).coeff (taylor (C β) P).natDegree≠0:=by
  rw[coeff_natDegree,leadingCoeff_taylor]
  exact leadingCoeff_ne_zero.mpr hp
 apply Nat.sInf_mem (s:={n:ℕ | ∃i,(taylor (C β) P).coeff i≠0 ∧
  n=3*rootMultiplicity α ((taylor (C β) P).coeff i)+2*i})
 exact⟨_,_,hi,rfl⟩
theorem t3X(hp:P≠0)(hq:Q≠0)(α β:k):
  mid α β (P*Q)≤ mid α β P+mid α β Q:=by
 obtain⟨i,hi,he⟩:=c5O hp α β
 obtain⟨j,hj,hf⟩:=c5O hq α β
 have hl:low (tLq α 3) 2 (taylor (C β) P*taylor (C β) Q)
   (mid α β (P*Q)):=by
  rw[←taylor_mul]
  intro b hb
  simp only[tLq]
  exact_mod_cast qsn hb α
 have hx:=fQ1 _ _ hl i j hi hj
 simp only[tLq] at hx
 omega
theorem qso(hp:P≠0)(α β:k):
  level α β 1 P+level α β 2 P≤mid α β P ∧
  mid α β P≤3*level α β 1 P∧mid α β P≤2*level α β 2 P:=by
 obtain⟨i,hi,he⟩:=c5O hp α β
 obtain⟨j,hj,hj'⟩:=c5L hp α β 1
 obtain⟨l,hl,hl'⟩:=c5L hp α β 2
 have h₁:=db3 hi α 1
 have h₂:=db3 hi α 2
 have h₃:=qsn hj α
 have h₄:=qsn hl α
 omega
theorem t3Y{A:Matrix (Fin n) (Fin n) (Polynomial k)}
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
theorem t3Z(h:x≤y)(h₀:x+y≤q)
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
theorem t3W(hp:Irreducible P)(hd:0<P.natDegree)(α β:k):
  (Polynomial.X-C α)^load α β P∣res P P.natDegree:=by
 let d:=P.natDegree
 let x:=level α β 1 P
 let y:=level α β 2 P
 let q:=mid α β P
 let r:=3*x-q
 let s:=2*q-3*y
 have hv:x+y≤q∧q≤3*x∧q≤2*y:=qso hp.ne_zero α β
 have hs:x≤y∧y≤2*x:=dbR hp.ne_zero α β
 have hy:y≤d:=fQZ hp hd α β
 have hr:r≤d:=by unfold r;omega
 have hs':s≤d:=by unfold s;omega
 have hc (i:ℕ) (h:(taylor (C β) P).coeff i≠0):
   2*(r-i)+(s-i)+3*(y-i)≤6*rootMultiplicity α ((taylor (C β) P).coeff i):=by
  have h₁:x≤1*rootMultiplicity α ((taylor (C β) P).coeff i)+i:=db3 h α 1
  have h₂:y≤2*rootMultiplicity α ((taylor (C β) P).coeff i)+i:=db3 h α 2
  have h₃:q≤3*rootMultiplicity α ((taylor (C β) P).coeff i)+2*i:=qsn h α
  unfold r s
  omega
 rw[←ce2.ce0.move (P:=P) rfl (C β)]
 unfold res
 refine t3Y (fun i=>2*row d r i+row d s i+3*row d y i) (fun j=>2*col d r j+col d s j+3*col d y j) ?_ ?_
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
  t3Z hs.1 hv.1 hv.2.1 hv.2.2 rfl rfl
 rw[←he]
 exact le_of_eq (by ring)
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
include K in
theorem t3V(hi:Function.Injective pin)(hp:Irreducible P)
  (hd:0<P.natDegree)(hu:P.natDegree<2130706433)(D:ℕ)(msg:ι→k):
  (∑i,load (pin i) (msg i) P)+D*(P.natDegree*P.natDegree) ≤
   (P.natDegree+(P.natDegree-1))*height D P:=by
 have hn:=fQ0 K hp hd hu
 have h₁:=sum_le_sum (s:=univ) fun i _=>
  (le_rootMultiplicity_iff hn).mpr (t3W hp hd (pin i) (msg i))
 exact(Nat.add_le_add_right (h₁.trans (ce2.ce0.total hi hn)) _).trans (high hp.ne_zero rfl hd D)
end aaa.bF1.c5K
end
end
section
noncomputable section
namespace aaa.bF1.c5K
open ce2.ce0 Polynomial Finset
open scoped Classical
variable {k:Type} [Field k] {d D e:ℕ} {P:Biv k}
def fSu (hd:0<d):Fin (d+(d-1)):=⟨d+(d-1)-1,by omega⟩
theorem qsu (h:P.natDegree=d) (hd:0<d) (j:Fin (d+(d-1))):
  P.leadingCoeff∣sylvester P (derivative P) d (d-1) (fSu hd) j:=by
 unfold sylvester
 rw[Matrix.of_apply]
 induction j using Fin.addCases with
 | left j=>
  rw[Fin.addCases_left]
  split
  next hj=>
   rw[coeff_derivative]
   by_cases he:(fSu hd).val-j.val+1=P.natDegree
   · rw[he,coeff_natDegree]
     exact dvd_mul_right ..
   rw[coeff_eq_zero_of_natDegree_lt (by simp only[fSu] at *;omega),zero_mul]
   exact dvd_zero _
  exact dvd_zero _
 | right j=>
  rw[Fin.addCases_right]
  split
  next hj=>
   by_cases he:(fSu hd).val-j.val=P.natDegree
   · rw[he,coeff_natDegree]
   rw[coeff_eq_zero_of_natDegree_lt (by simp only[fSu] at *;omega)]
   exact dvd_zero _
  exact dvd_zero _
theorem qsm (P:Biv k) (hd:0<P.natDegree):
  P.leadingCoeff∣res P P.natDegree:=by
 unfold res resultant
 rw[Matrix.det_apply']
 refine dvd_sum fun σ _=>dvd_mul_of_dvd_right ?_ _
 obtain⟨j,hj⟩:=σ.surjective (fSu hd)
 exact dvd_trans (show P.leadingCoeff ∣
   sylvester P (derivative P) P.natDegree (P.natDegree-1) (σ j) j by
    rw[hj];exact qsu rfl hd j) (dvd_prod_of_mem _ (mem_univ j))
theorem qsl (hp:P≠0) (hd:P.natDegree=d) (hd':0<d)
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
 let adj (i:Fin (d+(d-1))):=if i=fSu hd' then e-P.leadingCoeff.natDegree else 0
 have cost (i:Fin (d+(d-1))) (j:ℕ) (hj:i=fSu hd'→d≤j)
   (hl:P.coeff j≠0):(P.coeff j).natDegree+D*j+adj i≤z₀:=by
  unfold adj
  split
  next hi=>
   have heq:j=P.natDegree:=le_antisymm (le_natDegree_of_ne_zero hl) (hd.trans_le (hj hi))
   rw[heq,coeff_natDegree,hd]
   omega
  rw[add_zero]
  exact hle _ hl
 apply fQS (fun i=>r i+adj i) c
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
     have hc:=cost i _ (by intro h;subst i;unfold fSu;simp;omega)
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
     have hc:=cost i _ (by intro h;subst i;unfold fSu;simp;omega) hn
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
end aaa.bF1.c5K
end
end
section
noncomputable section
namespace aaa.bF1.c5K
open ce2.ce0 Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{d D e:ℕ}{P:Biv k}
theorem t4b(hp:Irreducible P)(hd:0<P.natDegree)(α β:k):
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
  have hx:=db3 he α 2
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
  (hn:sylvester (taylor (C β) P) (derivative (taylor (C β) P)) d (d-1) (fSu hd) j≠0):
  2*row d r (fSu hd)+row d t (fSu hd)+3*row d y (fSu hd)
   +6*rootMultiplicity α P.leadingCoeff ≤
   2*col d r j+col d t j+3*col d y j+
   6*rootMultiplicity α (sylvester (taylor (C β) P) (derivative (taylor (C β) P)) d (d-1)
    (fSu hd) j)∨rootMultiplicity α P.leadingCoeff=0:=by
 by_cases h:y=d
 · right
   exact t4b hp (by omega) α β (by omega)
 left
 have hm:(taylor (C β) P).natDegree=d:=(natDegree_taylor ..).trans he
 have hy':=qsu hm hd j
 rw[leadingCoeff_taylor] at hy'
 have hc:=(le_rootMultiplicity_iff (a:=α) hn).mpr ((pow_rootMultiplicity_dvd ..).trans hy')
 simp only[fSu,row] at *
 omega
theorem t4c{α β:k}{r t y:ℕ}(hd:0<d)(hp:Irreducible P)
  (he:P.natDegree=d)(hy:y=level α β 2 P)(hr:r≤y)(ht:t≤y)
  (hu:y≤d)
  (hw:∀i j,sylvester (taylor (C β) P) (derivative (taylor (C β) P)) d (d-1) i j≠0 →
   2*row d r i+row d t i+3*row d y i≤
   2*col d r j+col d t j+3*col d y j+
   6*rootMultiplicity α (sylvester (taylor (C β) P) (derivative (taylor (C β) P)) d (d-1) i j))
  (hh:6*e+∑j,(2*col d r j+col d t j+3*col d y j) ≤
    ∑i,(2*row d r i+row d t i+3*row d y i)):
  (Polynomial.X-C α)^(e+rootMultiplicity α P.leadingCoeff)∣res (taylor (C β) P) d:=by
 let w (i:Fin (d+(d-1))):=if i=fSu hd then 6*rootMultiplicity α P.leadingCoeff else 0
 refine t3Y (A:=sylvester (taylor (C β) P) (derivative (taylor (C β) P)) d (d-1))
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
theorem t4d(hp:Irreducible P)(hd:0<P.natDegree)(α β:k):
  (Polynomial.X-C α)^(load α β P+rootMultiplicity α P.leadingCoeff)∣res P P.natDegree:=by
 let d:=P.natDegree
 let x:=level α β 1 P
 let y:=level α β 2 P
 let q:=mid α β P
 let r:=3*x-q
 let s:=2*q-3*y
 have hv:x+y≤q∧q≤3*x∧q≤2*y:=qso hp.ne_zero α β
 have hs:x≤y∧y≤2*x:=dbR hp.ne_zero α β
 have hy:y≤d:=fQZ hp hd α β
 have hr:r≤d:=by unfold r;omega
 have hs':s≤d:=by unfold s;omega
 have hc (i:ℕ) (h:(taylor (C β) P).coeff i≠0):
   2*(r-i)+(s-i)+3*(y-i)≤6*rootMultiplicity α ((taylor (C β) P).coeff i):=by
  have h₁:x≤1*rootMultiplicity α ((taylor (C β) P).coeff i)+i:=db3 h α 1
  have h₂:y≤2*rootMultiplicity α ((taylor (C β) P).coeff i)+i:=db3 h α 2
  have h₃:q≤3*rootMultiplicity α ((taylor (C β) P).coeff i)+2*i:=qsn h α
  unfold r s
  omega
 rw[←ce2.ce0.move (P:=P) rfl (C β)]
 refine t4c (r:=r) (t:=s) hd hp rfl (show y=level α β 2 P from rfl)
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
  t3Z hs.1 hv.1 hv.2.1 hv.2.2 rfl rfl
 rw[←he]
 exact le_of_eq (by ring)
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
include K in
theorem ddX(hi:Function.Injective pin)(hp:Irreducible P)
  (hd:0<P.natDegree)(hu:P.natDegree<2130706433)
  (he:height D P=D*P.natDegree+e)(msg:ι→k):
  (∑i,load (pin i) (msg i) P)≤D*P.natDegree*(P.natDegree-1)+(2*P.natDegree-2)*e:=by
 have hn:=fQ0 K hp hd hu
 have h:=qsl hp.ne_zero rfl hd he
 obtain⟨G,hG⟩:=qsm P hd
 rw[hG] at hn h
 rw[natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at h
 have hw (i:ι):load (pin i) (msg i) P≤rootMultiplicity (pin i) G:=by
  have hh:=t4d hp hd (pin i) (msg i)
  rw[hG] at hh
  have hs:=(le_rootMultiplicity_iff hn).mpr hh
  rw[rootMultiplicity_mul hn] at hs
  omega
 exact(sum_le_sum (s:=univ) (fun i _=>hw i)).trans
  ((ce2.ce0.total hi (right_ne_zero_of_mul hn)).trans (by omega))
end aaa.bF1.c5K
end
end
section
noncomputable section
namespace aaa.bF1.bGQ
open c5K
open ce2.ce0 Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n d r s D z₀ e x y q i:ℕ}
 {P Q:Biv k}{α β:k}
def narrow(α β:k)(P:Biv k):=
 sInf {n:ℕ | ∃i,(taylor (C β) P).coeff i≠0 ∧
  n=4*rootMultiplicity α ((taylor (C β) P).coeff i)+3*i}
theorem qsr(h:(taylor (C β) P).coeff i≠0)(α:k):
  narrow α β P≤4*rootMultiplicity α ((taylor (C β) P).coeff i)+3*i:=
 Nat.sInf_le ⟨i,h,rfl⟩
theorem c5P(hp:P≠0)(α β:k):
  ∃i,(taylor (C β) P).coeff i≠0 ∧
   narrow α β P=4*rootMultiplicity α ((taylor (C β) P).coeff i)+3*i:=by
 have hi:(taylor (C β) P).coeff (taylor (C β) P).natDegree≠0:=by
  rw[coeff_natDegree,leadingCoeff_taylor]
  exact leadingCoeff_ne_zero.mpr hp
 apply Nat.sInf_mem (s:={n:ℕ | ∃i,(taylor (C β) P).coeff i≠0 ∧
  n=4*rootMultiplicity α ((taylor (C β) P).coeff i)+3*i})
 exact⟨_,_,hi,rfl⟩
theorem ubh(hp:P≠0)(hq:Q≠0)(α β:k):
  narrow α β (P*Q)≤narrow α β P+narrow α β Q:=by
 obtain⟨i,hi,he⟩:=c5P hp α β
 obtain⟨j,hj,hf⟩:=c5P hq α β
 have hl:low (tLq α 4) 3 (taylor (C β) P*taylor (C β) Q)
   (narrow α β (P*Q)):=by
  rw[←taylor_mul]
  intro b hb
  simp only[tLq]
  exact_mod_cast qsr hb α
 have hx:=fQ1 _ _ hl i j hi hj
 simp only[tLq] at hx
 omega
theorem shape(hp:P≠0)(α β:k):
  let x:=level α β 1 P
  let y:=level α β 2 P
  let q:=mid α β P
  let t:=level α β 3 P
  let s:=narrow α β P
  let z:=level α β 4 P
  x+q≤s∧s≤4*x∧s+y≤2*q∧y≤t∧q+t≤3*y∧t≤z∧z+y≤2*t:=by
 obtain⟨i,hi,he⟩:=c5L hp α β 1
 obtain⟨j,hj,hf⟩:=c5L hp α β 2
 obtain⟨r,hr,hg⟩:=c5O hp α β
 obtain⟨s,hs,hh⟩:=c5P hp α β
 obtain⟨l,hl,hm⟩:=c5L hp α β 3
 obtain⟨v,hv,hn⟩:=c5L hp α β 4
 have:=db3 hs α 1
 have:=qsn hs α
 have:=qsr hi α
 have:=qsr hr α
 have:=db3 hr α 2
 have:=db3 hl α 2
 have:=db3 hl α 4
 have:=qsn hj α
 have:=db3 hj α 3
 have:=db3 hv α 3
 dsimp only
 omega
theorem ubg(hp:Irreducible P)(hd:0<P.natDegree)(α β:k):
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
  have hx:=db3 he α 4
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
theorem qsi(hp:Irreducible P)(hd:0<P.natDegree)(α β:k):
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
  have hx:=db3 he α 4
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
theorem qss{A:Matrix (Fin n) (Fin n) (Polynomial k)}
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
 c5K.density x y q+(s-(x+q))^2+(t-y)^2+(z-t)^2
def load(α β:k)(P:Biv k):=
 density (level α β 1 P) (level α β 2 P) (mid α β P)
  (level α β 3 P) (narrow α β P) (level α β 4 P)
end aaa.bF1.bGQ
end
end
section
noncomputable section
namespace aaa.bF1.bGQ
open c5K ce2.ce0 Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n d D e i j x y q t s z:ℕ}
 {P:Biv k}{α β:k}
private theorem square(r:ℕ):r*(r-1)+r=r*r:=by
 cases r with
 | zero=>rfl
 | succ r=>rw[Nat.succ_sub_one];ring
private theorem ube(a v:ℕ):
  3*(a*(a-1))+(a+4*v)*(a+4*v-1)=4*((a+v)*(a+v-1))+12*v^2:=by
 nlinarith only[square a,square (a+4*v),square (a+v)]
private theorem ubf(a v:ℕ):
  2*(a*(a-1))+4*((a+3*v)*(a+3*v-1))=6*((a+2*v)*(a+2*v-1))+12*v^2:=by
 nlinarith only[square a,square (a+3*v),square (a+2*v)]
theorem qsk(h:x≤y)(h₀:x+y≤q)
  (h₁:q≤3*x)(h₂:q≤2*y)(h₃:x+q≤s)
  (h₄:s≤4*x)(h₅:s+y≤2*q)(h₆:y≤t)
  (h₇:q+t≤3*y)(h₈:t≤z)(h₉:z+y≤2*t)
  (a b c d f g:ℕ)(ha:a=4*x-s)(hb:b=3*s-4*q)
  (hc:c=2*q-3*y)(hd:d=3*y-2*t)(hf:f=4*t-3*z)(hg:g=z):
  3*(a*(a-1))+b*(b-1)+2*(c*(c-1))+2*(d*(d-1))+f*(f-1)+3*(g*(g-1))=
   12*density x y q t s z:=by
 have ha':=ube a (s-(x+q))
 rw[show a+4*(s-(x+q))=b by omega,show a+(s-(x+q))=3*x-q by omega] at ha'
 have hb':=ubf d (t-y)
 rw[show d+3*(t-y)=t by omega,show d+2*(t-y)=y by omega] at hb'
 have hv (a v:ℕ):
   a*(a-1)+3*((a+4*v)*(a+4*v-1))=4*((a+3*v)*(a+3*v-1))+12*v^2:=by
  nlinarith only[square a,square (a+4*v),square (a+3*v)]
 have hc':=hv f (z-t)
 rw[show f+4*(z-t)=g by omega,show f+3*(z-t)=t by omega] at hc'
 have ht:=t3Z h h₀ h₁ h₂ rfl hc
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
end aaa.bF1.bGQ
end
end
section
noncomputable section
namespace aaa.bF1.bGQ
open c5K ce2.ce0 Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n d D e i j x y q t s z:ℕ}
 {P:Biv k}{α β:k}
theorem qsq(a b c f g h s i j:ℕ)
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
theorem qsp(a b c f g h:ℕ)(h0:0<d)(ha:a≤h)(hb:b≤h)
  (hc:c≤h)(hf:f≤h)(hg:g≤h)(hh:h<d):
  mix (row d a (fSu h0)) (row d b (fSu h0)) (row d c (fSu h0))
   (row d f (fSu h0)) (row d g (fSu h0)) (row d h (fSu h0))=0:=by
 have hz (i:ℕ) (hi:i≤h):row d i (fSu h0)=0:=by
  simp only[row,fSu];omega
 rw[hz a ha,hz b hb,hz c hc,hz f hf,hz g hg,hz h le_rfl]
 rfl
theorem qsj(hp:Irreducible P)(hd:0<P.natDegree)(α β:k):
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
 have hv:x+y≤q∧q≤3*x∧q≤2*y:=qso hp.ne_zero α β
 have hs:x≤y∧y≤2*x:=dbR hp.ne_zero α β
 have hk:x+q≤s∧s≤4*x∧s+y≤2*q∧y≤t∧q+t≤3*y∧t≤z∧z+y≤2*t:=
  shape hp.ne_zero α β
 have hz:z≤d:=ubg hp hd α β
 have ha:a+s=4*x:=by unfold a;omega
 have hb:b+4*q=3*s:=by unfold b;omega
 have hc:c+3*y=2*q:=by unfold c;omega
 have hf:f+2*t=3*y:=by unfold f;omega
 have hg:g+3*z=4*t:=by unfold g;omega
 have step (i:ℕ) (h:(taylor (C β) P).coeff i≠0):
   mix (a-i) (b-i) (c-i) (f-i) (g-i) (z-i)
    ≤12*rootMultiplicity α ((taylor (C β) P).coeff i):=by
  have:=db3 h α 1
  have:=db3 h α 2
  have:=qsn h α
  have:=qsr h α
  have:=db3 h α 3
  have:=db3 h α 4
  apply trimmed<;>omega
 let U i:=mix (row d a i) (row d b i) (row d c i) (row d f i) (row d g i) (row d z i)
 let V j:=mix (col d a j) (col d b j) (col d c j) (col d f j) (col d g j) (col d z j)
 let A:=sylvester (taylor (C β) P) (derivative (taylor (C β) P)) d (d-1)
 have agv (i j) (hn:A i j≠0):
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
    have hw:=qsq a b c f g z 1 i.val j.val hj.1 h
    simp only[Nat.add_sub_cancel] at hw
    exact hw.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _)
   exact(hn rfl).elim
  | right j=>
   simp only[Fin.addCases_right] at hn ⊢
   split at hn
   next hj=>
    rw[if_pos hj]
    exact qsq a b c f g z 0 i.val j.val hj.1 (step _ hn)
   exact(hn rfl).elim
 let w (i:Fin (d+(d-1))):=if i=fSu hd then 12*rootMultiplicity α P.leadingCoeff else 0
 rw[←ce2.ce0.move (P:=P) rfl (C β)]
 refine qss (A:=A) (fun i=>U i+w i) V ?_ ?_
 · intro i j hn
   have ho:=agv i j hn
   unfold w
   split
   next hi=>
    subst i
    by_cases he:z=d
    · rw[qsi hp hd α β he,mul_zero,add_zero]
      exact ho
    have hu:U (fSu hd)=0:=
     qsp a b c f g z hd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hm:(taylor (C β) P).natDegree=d:=natDegree_taylor ..
    have ht:=qsu hm hd j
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
   12*load α β P:=qsk hs.1 hv.1 hv.2.1 hv.2.2 hk.1 hk.2.1 hk.2.2.1
  hk.2.2.2.1 hk.2.2.2.2.1 hk.2.2.2.2.2.1 hk.2.2.2.2.2.2 a b c f g z rfl rfl rfl rfl rfl rfl
 omega
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
include K in
theorem qst(hi:Function.Injective pin)(hp:Irreducible P)
  (hd:0<P.natDegree)(hu:P.natDegree<2130706433)
  (he:height D P=D*P.natDegree+e)(msg:ι→k):
  (∑i,load (pin i) (msg i) P)≤D*P.natDegree*(P.natDegree-1)+(2*P.natDegree-2)*e:=by
 have hn:=fQ0 K hp hd hu
 have h:=qsl hp.ne_zero rfl hd he
 obtain⟨G,hG⟩:=qsm P hd
 rw[hG] at hn h
 rw[natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at h
 have hw (i:ι):load (pin i) (msg i) P≤rootMultiplicity (pin i) G:=by
  have hh:=qsj hp hd (pin i) (msg i)
  rw[hG] at hh
  have hs:=(le_rootMultiplicity_iff hn).mpr hh
  rw[rootMultiplicity_mul hn] at hs
  omega
 exact(sum_le_sum (s:=univ) (fun i _=>hw i)).trans
  ((ce2.ce0.total hi (right_ne_zero_of_mul hn)).trans (by omega))
end aaa.bF1.bGQ
end
end
section
noncomputable section
namespace aaa.bF1
open ce2.ce0 Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{P Q:Biv k}
 {D d a b n c u v w z:ℕ}{ι:Type} [Fintype ι]{pin msg:ι→k}
def dct(pin msg:ι→k)(a b:ℕ)(P:Biv k):ℕ:=
 ∑i,(a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P)
theorem fRl(hp:P≠0)(hq:Q≠0)(pin msg:ι→k)(a b:ℕ):
  dct pin msg a b (P*Q)≤dct pin msg a b P+dct pin msg a b Q:=by
 unfold dct
 rw[←sum_add_distrib]
 apply sum_le_sum
 intro i _
 have h₁:=Nat.mul_le_mul_left a (dPW hp hq (pin i) (msg i) 1)
 have h₂:=Nat.mul_le_mul_left b (dPW hp hq (pin i) (msg i) 2)
 rw[mul_add] at h₁ h₂
 omega
theorem fRm(hi:Function.Injective pin)(hp:P≠0)(hd:P.natDegree=0)
  (ad3:a+2*b≤w)(D:ℕ)(msg:ι→k):
  dct pin msg a b P≤w*height D P:=by
 have hh (i:ι):a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P ≤
   w*rootMultiplicity (pin i) P.leadingCoeff:=by
  let T:=taylor (C (msg i)) P
  have hc:T.coeff T.natDegree=P.leadingCoeff:=by rw[coeff_natDegree];exact leadingCoeff_taylor ..
  have ht:T.coeff T.natDegree≠0:=by rw[hc];exact leadingCoeff_ne_zero.mpr hp
  have h₁:=db3 ht (pin i) 1
  have h₂:=db3 ht (pin i) 2
  have he:T.natDegree=0:=(natDegree_taylor ..).trans hd
  rw[hc,he,add_zero,one_mul] at h₁
  rw[hc,he,add_zero] at h₂
  refine(Nat.add_le_add (Nat.mul_le_mul_left a h₁) (Nat.mul_le_mul_left b h₂)).trans ?_
  rw[←mul_assoc b,mul_comm b 2,←add_mul]
  exact Nat.mul_le_mul_right _ ad3
 have hz:=sum_le_sum (s:=univ) (fun i _=>hh i)
 rw[←mul_sum] at hz
 refine hz.trans (Nat.mul_le_mul_left _ ((ce2.ce0.total hi
  (leadingCoeff_ne_zero.mpr hp)).trans ?_))
 have hl:P.coeff P.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hp
 have hs:=(height_le.mp (show height D P≤height D P from le_rfl)) _ hl
 rwa[coeff_natDegree,hd,mul_zero,add_zero] at hs
/-- A rational slope for the supporting line on irreducibles of degree d. -/
def aeQ(D d a b w c u v z:ℕ):Prop:=
 0<z∧u*(d+(d-1))≤z*w ∧
 u*(D*d*(d-1))+262144*v≤z*(c*d) ∧
 ∀x∈range (d+1), ∀y∈range (d+1),x≤y→y≤2*x →
  z*(a*x+b*y)≤u*(x*(x-1)+(y-x)^2)+v
instance (D d a b w c u v z:ℕ):Decidable (aeQ D d a b w c u v z):=by
 unfold aeQ
 infer_instance
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
include K in
theorem fRk(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:Irreducible P)(hd:0<P.natDegree)(hu:P.natDegree<2130706433)
  (hr:aeQ D P.natDegree a b w c u v z)(msg:ι→k):
  dct pin msg a b P+w*(D*P.natDegree)≤w*height D P+c*P.natDegree:=by
 let d:=P.natDegree
 have ht:=fQU K hi hp hd hu D msg
 obtain⟨e,he⟩:=Nat.exists_eq_add_of_le (cfV hp.ne_zero D)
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
  have hs:=dbR hp.ne_zero (pin i) (msg i)
  have hy:=fQZ hp hd (pin i) (msg i)
  exact h₃ _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega)) hs.1 hs.2
 have budget:=sum_le_sum (s:=univ) (fun i _=>cell i)
 rw[sum_add_distrib,←mul_sum,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at budget
 have hl:dct pin msg a b P≤w*e+c*d:=by
  apply le_of_mul_le_mul_left _ hz
  have hv:=Nat.mul_le_mul_left u hh
  rw[mul_add,←mul_assoc u (d+(d-1))] at hv
  have hc':=Nat.mul_le_mul_right e h₁
  rw[mul_add,←mul_assoc z w]
  unfold dct d at *
  omega
 rw[he,mul_add]
 unfold d at hl
 omega
structure dej(pin msg:ι→k) (D M:ℕ):Prop where
 test:∀(P:Biv k),P≠0→ P.natDegree=1 →
  ∃f:Polynomial k,f.natDegree≤D∧tr P f≠0 ∧
   M≤(∑i,if f.eval (pin i)=msg i then 1 else 0:ℕ)
variable{M:ℕ}
theorem dej.dex{f g:Polynomial k}(hne:f≠g)
  (hf:f.natDegree≤D)(hg:g.natDegree≤D)
  (hf':M≤(∑i,if f.eval (pin i)=msg i then 1 else 0:ℕ))
  (hg':M≤(∑i,if g.eval (pin i)=msg i then 1 else 0:ℕ)):
  dej pin msg D M:=by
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
theorem dej.linear(h:dej pin msg D M)(hi:Function.Injective pin)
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
  have hz:=fQZ hp hD (pin i) (msg i)
  by_cases hr:level (pin i) (msg i) 2 P=0
  · rw[hr];split<;>omega
  have he:=fRb (α:=pin i) (β:=msg i) hD hn (by omega)
  unfold abe at he
  split_ifs at he ⊢<;>omega
 have ht:=sum_le_sum (s:=univ) fun i _=>hh i
 rw[sum_add_distrib,sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul] at ht
 have hz:=(ce2.ce0.total hi hn).trans hdeg
 omega
structure Profile(D n a b w c:ℕ):Prop where
 char:n<2130706433
 constant:a+2*b≤w
 rate:∀d,2≤d→d≤n→ ∃u v z,aeQ D d a b w c u v z
def cfL(pin msg:ι→k)(D a b w c:ℕ)(P:Biv k):Prop:=
 ∀Q:Biv k,Q∣P→Irreducible Q→Q.natDegree=1 →
  dct pin msg a b Q+w*D≤w*height D Q+c
theorem dej.ce5(h:dej pin msg D M)(hi:Function.Injective pin)
  (hc:Fintype.card ι=262144)(hw:a+b≤w)(hc':(a+b)*(262144-M+D)≤c)
  (P:Biv k):cfL pin msg D a b w c P:=by
 intro Q _ hQ hD
 have hh (i:ι):a*level (pin i) (msg i) 1 Q+b*level (pin i) (msg i) 2 Q≤
   (a+b)*level (pin i) (msg i) 2 Q:=by
  rw[add_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (dbR hQ.ne_zero _ _).1) _
 have ht:=sum_le_sum (s:=univ) fun i _=>hh i
 rw[←mul_sum] at ht
 have hz:=h.linear hi hc hQ hD
 obtain⟨e,he⟩:=Nat.exists_eq_add_of_le (cfV hQ.ne_zero D)
 rw[hD,mul_one] at he
 have hh':(∑i,level (pin i) (msg i) 2 Q)≤262144-M+D+e:=by omega
 have ha:=Nat.mul_le_mul_left (a+b) hh'
 rw[mul_add] at ha
 have hb:=Nat.mul_le_mul_right e hw
 rw[he,mul_add]
 unfold dct
 omega
include K in
theorem fRe(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (h:Profile D n a b w c)(hp:P≠0)(hdeg:P.natDegree≤n)
  (hl:cfL pin msg D a b w c P):
  dct pin msg a b P+w*(D*P.natDegree)≤w*height D P+c*P.natDegree:=by
 induction P using WfDvdMonoid.induction_on_irreducible with
 | zero=>contradiction
 | unit G hu=>
  rw[natDegree_eq_zero_of_isUnit hu,mul_zero,mul_zero,mul_zero,add_zero,add_zero]
  exact fRm hi hp (natDegree_eq_zero_of_isUnit hu) h.constant D msg
 | mul P G hP hG ih=>
  rw[natDegree_mul hG.ne_zero hP] at hdeg ⊢
  have hgp:dct pin msg a b G+w*(D*G.natDegree)≤w*height D G+c*G.natDegree:=by
   by_cases h₀:G.natDegree=0
   · rw[h₀,mul_zero,mul_zero,mul_zero,add_zero,add_zero]
     exact fRm hi hG.ne_zero h₀ h.constant D msg
   by_cases h₁:G.natDegree=1
   · rw[h₁,mul_one,mul_one]
     exact hl G (dvd_mul_right ..) hG h₁
   obtain⟨u,v,z,hr⟩:=h.rate G.natDegree (by omega) (by omega)
   exact fRk K hi hc hG (by omega) (lt_of_le_of_lt (by omega) h.char) hr msg
  have ht:=ih hP (by omega) (fun Q hq=>hl Q (dvd_mul_of_dvd_right hq _))
  have hh:=Nat.mul_le_mul_left w (fQX hG.ne_zero hP D)
  rw[mul_add] at hh
  rw[mul_add D,mul_add w,mul_add c]
  have:=fRl hG.ne_zero hP pin msg a b
  omega
end aaa.bF1
end
end
section
noncomputable section
namespace aaa.bF1
open ce2.ce0 Polynomial Finset
open scoped Classical
open aaa.adI abk.Geometry abk.agR abk.asb
open aeP Raw aae
variable{k:Type} [Field k]{H:ahI k}{ν:Shape}
 {D d a b n c u v w z:ℕ}{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
def c2R(pin msg:ι→k)(μ:ι→ℕ)(H:ahI k)(ν:Shape)(u:ℕ):Prop:=
 ∀i,μ i≤ν.degree+level (pin i) (msg i) 1 (fiber H ν) ∧
  μ i+(u+2)/3≤ν.degree+level (pin i) (msg i) 2 (fiber H ν)
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
include K in
theorem deD(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (h:Profile D n a b w c)(hf:fiber H ν≠0)(hd:H.totalDegree≤n+ν.degree)
  (hl:cfL pin msg D a b w c (fiber H ν))(hbc:w*D≤c)
  (hr:c2R pin msg μ H ν u):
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
 have hdeg:=dem hf
 have hag:=fRe K hi hc h hf (by omega) hl
 obtain⟨e,he⟩:=Nat.exists_eq_add_of_le hdeg
 have hfib:=Nat.mul_le_mul_left w (fQ4 hf D)
 rw[mul_add] at hfib
 have hb:=Nat.mul_le_mul_right e hbc
 have htot:H.totalDegree-ν.degree=(fiber H ν).natDegree+e:=by omega
 have hmul:w*(D*H.totalDegree)=w*(D*(fiber H ν).natDegree)+w*(D*ν.degree)+w*D*e:=by
  rw[he];ring
 rw[htot,hmul,mul_add c]
 unfold dct at hag
 unfold P at hj
 omega
variable[CharP k 2130706433]
theorem db4(hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)
  (hH:Raw.index H=u)(hne:fiber H ν≠0)(hm:∀i,ajj (pin i) (msg i) H (μ i)):
  c2R pin msg μ H ν u:=
 fun i=>adI.c2Q.fRg hu hν hw hH (c2W H ν) hne (hm i)
include K in
theorem fRf(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (h:Profile D n a b w c)(hdata:dej pin msg D 178295)
  (hwc:(a+b)*(83849+D)≤c)(hbc:w*D≤c)
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (hf:fiber H ν≠0)(hd:H.totalDegree≤n+ν.degree)
  (hm:∀i,ajj (pin i) (msg i) H (μ i)):
  (a+b)*(∑i,μ i)+b*((u+2)/3)*262144+w*(D*H.totalDegree)
   ≤ w*Raw.altitude D H+(a+b)*ν.degree*262144+c*(H.totalDegree-ν.degree):=by
 have ad3:=h.constant
 exact deD K hi hc h hf hd (hdata.ce5 hi hc (by omega) hwc _)
  hbc (db4 hu hν hw hH hf hm)
include K in
theorem fRh(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (h:Profile D n a b w c)(hdata:dej pin msg D 178295)
  (hwc:(a+b)*(83849+D)≤c)(hbc:w*D≤c)
  (hH:Raw.index H=6)(hy:H.degreeOf 3=2)(hd:H.totalDegree≤n+2)
  (hm:∀i,ajj (pin i) (msg i) H (μ i)):
  (a+b)*(∑i,μ i)+b*2*262144+w*(D*H.totalDegree)
   ≤ w*Raw.altitude D H+(a+b)*2*262144+c*(H.totalDegree-2):=by
 obtain⟨ν,hν,hw,hd',hf⟩:=fQ6 hH hy
 have hh:=fRf K hi hc h hdata hwc hbc (Or.inl rfl) hν hw hH hf (by omega) hm
 rwa[hd'] at hh
end aaa.bF1
end
end
section
end
section
namespace aaa.adI.c2Q.dFm
open Finset
variable{i u k n:ℕ}{x:Tri}{F:Tri→ℤ}
/-- A radix with a gap between successive signed digits. -/
def are:ℤ:=35184372088832
def scale(i:ℕ):ℤ:=are^i
def m9A(i:ℕ)(p:ℤ):=(2*p+scale i)/(2*scale i)
def digit(i:ℕ)(p:ℤ):=m9A i p-are*m9A (i+1) p
def close(i:ℕ)(p:ℤ):Prop:= |scale i*m9A i p-p| *524288≤ scale i
instance (i:ℕ) (p:ℤ):Decidable (close i p):=by unfold close;infer_instance
theorem naZ(x:Tri)(a:ℤ)(f g:Tri→ℤ):
  a*moment x f-moment x g=moment x (fun y=>a*f y-g y):=by
 simp only[moment,Finset.mul_sum, ←Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 apply Finset.sum_congr rfl
 intro r _
 ring
private theorem naW{g:ℕ→ℤ}{d:ℤ}(n:ℕ)(h:∀i, |g i| * 524288≤d):
  |∑i∈range (n+1),fzn n i*g i| * 524288≤2^n*d:=by
 apply(mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (show(0:ℤ)≤524288 by decide)).trans
 rw[sum_mul]
 have hsum:(∑i∈range (n+1),(n.choose i:ℤ))=2^n:=by
  exact_mod_cast Nat.sum_range_choose n
 rw[←hsum,sum_mul]
 apply sum_le_sum
 intro i _
 rw[abs_mul,fzn,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
  abs_of_nonneg (Int.ofNat_nonneg _),mul_assoc]
 exact mul_le_mul_of_nonneg_left (h i) (Int.ofNat_nonneg _)
theorem naY{F:Tri→ℤ}{d:ℤ}(x:Tri)(h:∀y, |F y| * 524288≤d):
  |moment x F| * 524288≤2^size x*d:=by
 simp only[moment,mul_assoc, ←Finset.mul_sum,size,pow_add]
 apply naW
 intro i
 apply naW
 intro j
 exact naW _ (fun k=>h (fzk x i j k))
theorem gj8(i:ℕ):0<scale i:=pow_pos (by decide:(0:ℤ)<are) i
/-- Numbering from the largest third exponent downwards, within each fixed weight. -/
def af6(a:ℕ):=(a*a+6*a)/12
def rank(x:Tri):=af6 (x.1+2*x.2.1)-x.2.1
private theorem band:aaq.check (fun a=>
  decide (a/2≤af6 a∧af6 a≤32) &&
  aaq.check (fun b=>decide (a+3≤b→af6 a+b/2<af6 b)) 18) 18=true:=
 by decide+kernel
private theorem naX{a:ℕ}(ha:a≤17):
  a/2≤af6 a∧af6 a≤32:=by
 have h:=aaq.checked band (i:=a) (by omega)
 rw[Bool.and_eq_true] at h
 exact of_decide_eq_true h.1
private theorem ku7{a b:ℕ}(ha:a≤17)(hb:b≤17)
  (h:a+3≤b):af6 a+b/2<af6 b:=by
 have ht:=aaq.checked band (i:=a) (by omega)
 rw[Bool.and_eq_true] at ht
 have ht':=ht.2
 exact of_decide_eq_true (aaq.checked ht' (i:=b) (by omega)) h
theorem m9B(x:Tri)(hx:wt x≤17):rank x≤32:=by
 unfold rank
 exact(Nat.sub_le ..).trans (naX (by unfold wt at hx;omega)).2
theorem m9C(x y:Tri)(hx:wt x≤17)(h:wt x=wt y)(e:rank x=rank y):
  x=y:=by
 unfold wt at hx h
 unfold rank at e
 have hx':x.1+2*x.2.1≤17:=by omega
 have hy':y.1+2*y.2.1≤17:=by omega
 have h₁:=naX hx'
 have h₂:=naX hy'
 have h₃:=ku7 hx' hy'
 have h₄:=ku7 hy' hx'
 have h₅:x.1+2*x.2.1=y.1+2*y.2.1:=by omega
 rw[h₅] at e h₁
 ext<;>omega
def target(x:Tri)(u i:ℕ):ℤ:=
 if wt x=u∧i≤rank x then scale (rank x-i) else 0
def aAS(x:Tri)(u:ℕ):ℤ:=
 if wt x=u then scale (rank x) else 0
theorem na0(x:Tri)(u i:ℕ):
  |scale i*target x u i-aAS x u| * 2≤ scale i:=by
 let r:=rank x
 have hp:=gj8 i
 unfold target aAS
 by_cases hw:wt x=u
 · change |scale i*(if wt x=u∧i≤r then scale (r-i) else 0) -
     (if wt x=u then scale r else 0)| * 2≤ scale i
   by_cases hr:i≤r
   · rw[if_pos ⟨hw,hr⟩,if_pos hw,scale,scale,scale,←pow_add,Nat.add_sub_of_le hr,sub_self,abs_zero]
     simpa[scale] using hp.le
   rw[if_neg (by omega),if_pos hw,mul_zero,zero_sub,abs_neg,abs_of_pos (gj8 r)]
   have ht:r+1≤ i:=by omega
   refine(mul_le_mul_of_nonneg_left (show(2:ℤ)≤are by decide) (gj8 r).le).trans ?_
   rw[scale,←pow_succ,scale]
   exact pow_le_pow_right₀ (by decide) ht
 rw[if_neg (by simp[hw]),if_neg hw,mul_zero,sub_zero,abs_zero,zero_mul]
 exact hp.le
private theorem decode{d q c t:ℤ}(hd:0<d)(hq: |d*q-c| * 4≤d)
  (ht: |d*t-c| *2≤d):q=t:=by
 by_contra he
 have hs:d≤ |d*(q-t)| := by
  rw[abs_mul,abs_of_pos hd]
  exact(le_mul_of_one_le_right hd.le (show(1:ℤ)≤ |q-t| by
   have:0 < |q-t| := abs_pos.mpr (sub_ne_zero.mpr he)
   omega))
 rw[mul_sub] at hs
 have htri:=abs_sub_le (d*q) c (d*t)
 rw[abs_sub_comm c (d*t)] at htri
 omega
theorem aa5(hx:wt x≤17)(hF:∀y,close i (F y))
  (hm:moment x F=aAS x u):moment x (fun y=>m9A i (F y))=target x u i:=by
 apply decode (gj8 i) _ (na0 x u i)
 rw[←hm,naZ]
 have hb:=naY (F:=fun y=>scale i*m9A i (F y)-F y) x hF
 have hn:size x≤17:=by unfold wt at hx;unfold size;omega
 have h₂:(2:ℤ)^size x≤131072:=
  (pow_le_pow_right₀ (by decide:(1:ℤ)≤2) hn).trans_eq (by decide)
 have:=hb.trans (mul_le_mul_of_nonneg_right h₂ (gj8 i).le)
 omega
theorem recover(hx:wt x≤17)(hF:∀y,close i (F y))(hG:∀y,close (i+1) (F y))
  (hm:moment x F=aAS x u):
  moment x (fun y=>digit i (F y)) =
   if wt x=u∧rank x=i then 1 else 0:=by
 have h₁:=aa5 hx hF hm
 have h₂:=aa5 hx hG hm
 have hs:moment x (fun y=>digit i (F y)) =
   moment x (fun y=>m9A i (F y))-are*moment x (fun y=>m9A (i+1) (F y)):=by
  simp only[moment,Finset.mul_sum,←Finset.sum_sub_distrib,digit]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring
 rw[hs,h₁,h₂,target,target]
 split_ifs
 all_goals try omega
 all_goals try simp[scale, *]
 all_goals
  rw[show rank x-i=(rank x-(i+1))+1 by omega,pow_succ']
  ring
end aaa.adI.c2Q.dFm
end
section
namespace aaa.adI.c2Q.dFm
open Finset
variable{i u k n:ℕ}{x v:Tri}{p:ℕ→ℤ}
def m9D(f:ℕ→ℤ):ℕ→ℤ
 | 0=>0
 | n+1=>m9D f n+f n
theorem m9E(f:ℕ→ℤ)(n:ℕ):m9D f n= ∑j∈range n,f j:=by
 induction n with
 | zero=>simp[m9D]
 | succ n ih=>rw[m9D,ih,sum_range_succ]
def m9y(x:Tri)(f:Tri→ℤ):ℤ:=
 m9D (fun i=>m9D (fun j=>m9D (fun r=>
  fzn x.1 i*fzn x.2.1 j*fzn x.2.2 r*f (fzk x i j r))
  (x.2.2+1)) (x.2.1+1)) (x.1+1)
theorem m9z(x:Tri)(f:Tri→ℤ):m9y x f=moment x f:=by
 simp only[m9y,m9E,moment]
def ai3(u:ℕ)(g:Tri→Bool):Bool:=
 aaq.check (fun r=>aaq.check (fun q=>aaq.check (fun a=>g (a,q,r))
  (u-3*r-2*q+1)) ((u-3*r)/2+1)) (u/3+1)
theorem m9F{g:Tri→Bool}(h:ai3 u g)(hx:wt x≤u):g x:=by
 obtain⟨a,q,r⟩:=x
 change a+2*q+3*r≤u at hx
 unfold ai3 at h
 have hr:=aaq.checked h (i:=r) (by omega)
 have hq:=aaq.checked hr (i:=q) (by omega)
 exact aaq.checked hq (i:=a) (by omega)
def read(m:ℕ)(p:ℕ→ℤ)(x:Tri):ℤ:=
 if wt x≤ m then p (x.1+32*x.2.1+512*x.2.2) else 0
def check(u k:ℕ)(p:ℕ→ℤ):Bool:=
 let m:=stop u k
 decide (u≤17) &&
  ai3 m (fun y=>aaq.check (fun i=>decide (close i (read m p y))) 34) &&
  ai3 u (fun x=>if u≤wt x+k then
   decide (m9y x (read m p)=aAS x u) else true)
def Has(u k:ℕ):Prop:=
 ∀v:Tri,wt v=u→ ∃f:Tri→ℤ,(∀y,stop u k<wt y→f y=0) ∧
  (∀x,wt x≤u→u≤wt x+k→moment x f=if x=v then 1 else 0)
theorem m9x(h:check u k p):Has u k:=by
 simp only[check,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hu,hd⟩,hm⟩:=h
 intro v hv
 let i:=rank v
 let F:=read (stop u k) p
 have hi:i≤32:=m9B v (hv.trans_le hu)
 have hz (y:Tri) (hy:stop u k<wt y):F y=0:=if_neg (not_le.mpr hy)
 have hclose (j:ℕ) (hj:j<34) (y:Tri):close j (F y):=by
  by_cases hy:wt y≤ stop u k
  · exact of_decide_eq_true (aaq.checked (m9F hd hy) hj)
  rw[hz y (lt_of_not_ge hy)]
  have hs:m9A j 0=0:=by
   unfold m9A
   rw[mul_zero,zero_add]
   have:=gj8 j
   exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  simpa[close,hs] using (gj8 j).le
 refine⟨fun y=>digit i (F y),?_,?_⟩
 · intro y hy
   change digit i (F y)=0
   rw[hz y hy]
   have ht (j:ℕ):m9A j 0=0:=by
    unfold m9A
    rw[mul_zero,zero_add]
    have:=gj8 j
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
   simp[digit,ht]
 intro x hx hk
 have he:=m9F hm hx
 rw[if_pos hk,decide_eq_true_eq,m9z] at he
 have hc:(wt x=u∧rank x=i)↔x=v:=by
  refine⟨fun hs=> ?_,fun h=>by subst x;exact⟨hv,rfl⟩⟩
  exact m9C x v (hx.trans hu) (hs.1.trans hv.symm) hs.2
 rw[recover (hx.trans hu) (hclose i (by omega)) (hclose (i+1) (by omega)) he]
 simp only[hc]
def top(v:Tri)(x:Tri):ℤ:=if x=v then (-1)^size v else 0
theorem m9G(hx:wt x≤wt v):
  moment x (top v)=if x=v then 1 else 0:=by
 have acv (a b c:ℕ) (ha:a≤x.1) (hb:b≤x.2.1) (hc:c≤x.2.2)
   (hs:a≠x.1∨b≠x.2.1∨c≠x.2.2):
   top v (fzk x a b c)=0:=by
  apply if_neg
  intro he
  subst v
  unfold fzk wt at *
  simp only at hx
  omega
 unfold moment
 rw[sum_eq_single_of_mem x.1 (mem_range.mpr (by omega))]
 · rw[sum_eq_single_of_mem x.2.1 (mem_range.mpr (by omega))]
   · rw[sum_eq_single_of_mem x.2.2 (mem_range.mpr (by omega))]
     · have hh:fzk x x.1 x.2.1 x.2.2=x:=by simp[fzk]
       rw[hh,top]
       split
       next he=>
        subst v
        simp only[fzn,Nat.choose_self,Int.cast_one,Nat.cast_one,mul_one,←pow_add,←pow_add,size]
        rw[←two_mul,pow_mul]
        norm_num
       · rw[mul_zero]
     intro c hc h
     rw[acv _ _ _ le_rfl le_rfl (Nat.le_of_lt_succ (mem_range.mp hc)) (.inr (.inr h)),mul_zero]
   intro b hb h
   apply sum_eq_zero
   intro c hc
   rw[acv _ _ _ le_rfl (Nat.le_of_lt_succ (mem_range.mp hb))
     (Nat.le_of_lt_succ (mem_range.mp hc)) (.inr (.inl h)),mul_zero]
 intro a ha h
 apply sum_eq_zero
 intro b hb
 apply sum_eq_zero
 intro c hc
 rw[acv _ _ _ (Nat.le_of_lt_succ (mem_range.mp ha)) (Nat.le_of_lt_succ (mem_range.mp hb))
   (Nat.le_of_lt_succ (mem_range.mp hc)) (.inl h),mul_zero]
theorem tail(h:(u+2)/3≤k):Has u k:=by
 intro v hv
 refine⟨top v,?_,fun _ hx _=>m9G (hx.trans_eq hv.symm)⟩
 intro y hy
 apply if_neg
 unfold stop at hy
 intro e
 subst y
 omega
end aaa.adI.c2Q.dFm
end
section
noncomputable section
namespace aaa.adI.c2Q
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:ahI k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => ce2.ce0.Biv k
/-- For every multiplicity, recover the top coefficient after discarding
    the last w-z columns of the local expansion when z < w. -/
def dcu(u w:ℕ):Prop:=
 w≤u∧ ∀z:ℕ, ∀v:Tri,wt v=u→ ∃f:Tri→ℤ,
  (∀y,min u (u-w+z)<wt y→f y=0) ∧
  (∀x,wt x≤u→u≤wt x+z→moment x f=if x=v then 1 else 0)
theorem na4(u:ℕ):dcu u 0:=by
 refine⟨by omega,fun z v hv=>⟨dFm.top v,?_,fun _ hx _=>dFm.m9G (hx.trans_eq hv.symm)⟩⟩
 intro y hy
 apply if_neg
 intro e
 subst y
 omega
theorem dFB(h:∀z,z<(u+2)/3→dFm.Has u z):dcu u ((u+2)/3):=by
 refine⟨by omega,fun z=> ?_⟩
 by_cases hz:z<(u+2)/3
 · exact h z hz
 exact dFm.tail (le_of_not_gt hz)
theorem nbb[CharP k 2130706433]{h:Poly}
  {w:ℕ}(hu:dcu u w)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m≤ν.degree+z+j∧m+w≤ν.degree+2*z+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(c6p ν).trans hw
 obtain⟨G,hg,hG⟩:=aHN α (aF7.mpr ⟨le_rfl,hH.le⟩)
 have hh:aGg α^(m+u)∣aHn α β (aH2 α 0 G):=by
  rw[hG,map_mul,map_pow,aGg,aHo,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[asp hg hG _ (by rw[c6m,h₀]),c6m,h₀,Nat.sub_self,pow_zero,one_mul,he]
 obtain⟨f,hf,hf'⟩:=hu.2 z (pos ν) h₀
 have h₁:=j7O hν h₀ he' hg hG hf' β j
 have h₂:m+u<(size (pos ν)+j)+min u (u-w+z)+(z+1):=by
  by_contra! hneg
  have hh':=c6q hf (aIZ hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (fAn (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=c6o ν
 have hwu:=hu.1
 change m≤ν.degree+z+j∧m+w≤ν.degree+2*z+j
 omega
open bF1
variable{ι:Type} [Fintype ι][CharP k 2130706433]{pin msg:ι→k}{μ:ι→ℕ}
theorem nba{w:ℕ}(hu:dcu u w)(hH:Raw.index H=u)(hne:H≠0)
  (hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hm:∀i,ajj (pin i) (msg i) H (μ i))(d:ℕ):
  ∃t,(u+2)/3≤t∧t≤H.totalDegree ∧
   (∑i,μ i)+d*t≤altitude d H+262144*t ∧
   (∑i,μ i)+262144*w+2*d*t≤2*altitude d H+262144*t:=by
 obtain⟨ν,hν,hw,h⟩:=fQ5 hne hH
 let P:=fiber H ν
 let r:=P.natDegree
 let q:=P.coeff r
 have hq:q≠0:=by
  rw[show q=P.coeff P.natDegree from rfl,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr h
 have hlt:(u+2)/3≤ν.degree:=by
  rw[ad8] at hw
  rw[adW]
  omega
 have hheight:q.natDegree+d*r+d*ν.degree≤altitude d H:=
  (Nat.add_le_add_right (height_le.mp le_rfl _ hq) _).trans (fQ4 h d)
 let z:=fun i=>Polynomial.rootMultiplicity (pin i) q
 have hz: ∑i,z i≤q.natDegree:=
  aLh hi hq (fun i _=>Polynomial.pow_rootMultiplicity_dvd q _)
 have hj (i:ι):
   μ i≤ν.degree+z i+r∧μ i+w≤ν.degree+2*z i+r:=by
  have hq':(Polynomial.taylor (Polynomial.C (msg i)) P).coeff r=q:=by
   rw[show r=P.natDegree from rfl,←Polynomial.natDegree_taylor P (Polynomial.C (msg i)),
    Polynomial.coeff_natDegree,Polynomial.leadingCoeff_taylor]
   exact Polynomial.coeff_natDegree.symm
  have hr:=nbb hu hν hw hH (c2W H ν) (hm i) (j:=r) (by
   rw[hq'];exact hq)
  dsimp only[P] at hq'
  simp only[hq'] at hr
  exact hr
 have h₁:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(hj i).1)
 have h₂:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(hj i).2)
 simp only[sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul,←Finset.mul_sum] at h₁ h₂
 refine⟨r+ν.degree,by omega,dem h,?_⟩
 rw[Nat.mul_add,Nat.mul_add,Nat.mul_add]
 rw[mul_assoc,mul_assoc]
 omega
theorem na7{w:ℕ}(hu:dcu u w)(hH:Raw.index H=u)(hne:H≠0)
  (hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hm:∀i,ajj (pin i) (msg i) H (μ i)):
  (∑i,μ i)≤altitude 132167 H+129977*H.totalDegree ∧
  132167*(∑i,μ i)+262144*(129977*w)≤262144*altitude 132167 H:=by
 obtain⟨t,_,hb,h₁,h₂⟩:=nba hu hH hne hi hc hm 132167
 omega
end aaa.adI.c2Q
end
end
section
noncomputable section
namespace aaa.adI.c2Q
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:ahI k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => ce2.ce0.Biv k
variable{n r:ℕ}
theorem c8a[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hn:3≤n)(hn':n≤5)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x)):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m≤ν.degree+z+j∧m+3≤ν.degree+2*z+j∧2*m+n≤2*(ν.degree+j)+3*z:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have hb:m≤ν.degree+z+j:=(j7S hu hν hw hH he hm hj).1
 have liftRow (p r:ℕ) (hp:p≤n) (hr:r≤u) (hx:j8v u z p r=true):
   m+r≤ν.degree+z+j:=
  j8x hu hν hw hH he hm hj (fun x h h'=>hp.trans (hmin x h h')) hx hr
 change m≤ν.degree+z+j∧m+3≤ν.degree+2*z+j∧2*m+n≤2*(ν.degree+j)+3*z
 by_cases hz:z<3
 · have h₁:=liftRow 3 (3-z) hn (by omega) (j8w hu (by omega))
   by_cases heq:n=5∧z=2
   · have h₂:=liftRow 5 2 (by omega) (by omega) (j8w hu (by omega))
     omega
   omega
 by_cases h₃:4≤n∧z=3
 · have h₄:=liftRow 4 1 (by omega) (by omega) (j8w hu (by omega))
   omega
 by_cases h₄:n=5∧z=4
 · have h₅:=liftRow 5 1 (by omega) (by omega) (j8w hu (by omega))
   omega
 omega
open ce2.ce0 in
theorem c7K[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))(hne:h≠0)
  (hm:ajj α β H m)(hmin:∀x∈H.support,ord x=u→3≤size (pos x)):
  m≤ν.degree+level α β 1 h∧m+3≤ν.degree+level α β 2 h:=by
 constructor
 · obtain⟨j,hj,h⟩:=c5L hne α β 1
   rw[h,one_mul,←add_assoc]
   exact(c8a hu hν hw hH he hm hj le_rfl (by decide) hmin).1
 obtain⟨j,hj,h⟩:=c5L hne α β 2
 rw[h,←add_assoc ν.degree]
 exact(c8a hu hν hw hH he hm hj le_rfl (by decide) hmin).2.1
open bF1
variable{ι:Type} [Fintype ι][CharP k 2130706433]{pin msg:ι→k}{μ:ι→ℕ}
theorem j8u(hu:u=6∨u=7)(hH:Raw.index H=u)(hne:H≠0)
  (hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hm:∀i,ajj (pin i) (msg i) H (μ i))(d:ℕ)
  (hn:3≤n)(hn':n≤5)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x)):
  ∃t,n≤t∧t≤H.totalDegree ∧
   (∑i,μ i)+d*t≤altitude d H+262144*t ∧
   (∑i,μ i)+262144*3+2*d*t≤2*altitude d H+262144*t ∧
   2*(∑i,μ i)+262144*n+3*d*t≤3*altitude d H+2*262144*t:=by
 obtain⟨ν,hν,hw,h⟩:=fQ5 hne hH
 let P:=fiber H ν
 let r:=P.natDegree
 let q:=P.coeff r
 have hq:q≠0:=by
  rw[show q=P.coeff P.natDegree from rfl,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr h
 have hlt:n≤ν.degree:=by
  have hp:H.coeff (ν+Finsupp.single 0 r)≠0:=by
   rw[←c2W]
   exact hq
  have hl:=hmin _ (MvPolynomial.mem_support_iff.mpr hp) (by
   rw[←c6p,c6m,c6p,hw])
  rw[c6m] at hl
  rw[c6o]
  omega
 have hheight:q.natDegree+d*r+d*ν.degree≤altitude d H:=
  (Nat.add_le_add_right (height_le.mp le_rfl _ hq) _).trans (fQ4 h d)
 let z:=fun i=>Polynomial.rootMultiplicity (pin i) q
 have hz: ∑i,z i≤q.natDegree:=
  aLh hi hq (fun i _=>Polynomial.pow_rootMultiplicity_dvd q _)
 have hj (i:ι):
   μ i≤ν.degree+z i+r∧μ i+3≤ν.degree+2*z i+r ∧
   2*μ i+n≤2*(ν.degree+r)+3*z i:=by
  have hq':(Polynomial.taylor (Polynomial.C (msg i)) P).coeff r=q:=by
   rw[show r=P.natDegree from rfl,←Polynomial.natDegree_taylor P (Polynomial.C (msg i)),
    Polynomial.coeff_natDegree,Polynomial.leadingCoeff_taylor]
   exact Polynomial.coeff_natDegree.symm
  have hr:=c8a hu hν hw hH (c2W H ν) (hm i) (j:=r) (by
   rw[hq'];exact hq) hn hn' hmin
  dsimp only[P] at hq'
  simp only[hq'] at hr
  exact hr
 have h₁:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(hj i).1)
 have h₂:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(hj i).2.1)
 have h₃:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(hj i).2.2)
 simp only[sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul,←Finset.mul_sum] at h₁ h₂ h₃
 refine⟨r+ν.degree,by omega,dem h,?_⟩
 simp only[mul_assoc,Nat.mul_add] at h₃ ⊢
 omega
theorem dew(hu:u=6∨u=7)(hH:Raw.index H=u)(hne:H≠0)
  (hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hm:∀i,ajj (pin i) (msg i) H (μ i))(d:ℕ)
  (hmin:∀x∈H.support,ord x=u→5≤size (pos x)):
  ∃t,5≤t∧t≤H.totalDegree ∧
   (∑i,μ i)+d*t≤altitude d H+262144*t ∧
   (∑i,μ i)+262144*3+2*d*t≤2*altitude d H+262144*t ∧
   2*(∑i,μ i)+262144*5+3*d*t≤3*altitude d H+2*262144*t:=by
 exact j8u hu hH hne hi hc hm d (by decide) (by decide) hmin
end aaa.adI.c2Q
end
end
section
noncomputable section
namespace aaa.bF1
open ce2.ce0 Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{P:Biv k}
 {D d a b n c u v w z:ℕ}{ι:Type} [Fintype ι]{pin msg:ι→k}
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
local notation "φ" => algebraMap (Polynomial k) K
def fQO(P:Biv k):=(P.natDegree:Polynomial k)*P.leadingCoeff
def tip(P:Biv k):= -P.coeff (P.natDegree-1)
def abZ(P:Biv k)(q:Polynomial k):=
 (∑i∈range P.natDegree,(P.natDegree:Polynomial k)*P.coeff i*q^i*fQO P^(P.natDegree-1-i)) +
  q^P.natDegree
include K in
theorem fQP(hp:P≠0)(hd:0<P.natDegree)(hu:P.natDegree<2130706433):
  φ (fQO P)≠0:=by
 rw[fQO,map_mul,map_natCast]
 refine mul_ne_zero ?_ ?_
 · exact fun he=>hu.not_ge (Nat.le_of_dvd hd ((CharP.cast_eq_zero_iff K 2130706433 _).mp he))
 · exact map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective _ _) (mem_nonZeroDivisors_of_ne_zero
    (leadingCoeff_ne_zero.mpr hp))
include K in
theorem fQL(hn:φ (fQO P)≠0)(q:Polynomial k):
  φ (abZ P q)*φ P.leadingCoeff =
  eval (φ q/φ (fQO P)) (P.map φ)*(φ (fQO P))^P.natDegree:=by
 have hi:Function.Injective φ:=IsFractionRing.injective _ _
 rw[abZ,map_add,map_sum,eval_eq_sum_range,natDegree_map_eq_of_injective hi,
  sum_range_succ,add_mul,add_mul,sum_mul,sum_mul]
 congr 1
 · apply sum_congr rfl
   intro i hi'
   rw[coeff_map,map_mul,map_mul,map_mul,map_pow,map_pow,div_pow]
   have hz:P.natDegree=i+1+(P.natDegree-1-i):=by have:=mem_range.mp hi';omega
   conv_rhs=>rhs;rw[hz,pow_add,pow_succ]
   field_simp
   conv_rhs=>rw[fQO,map_mul]
   ring
 · rw[coeff_map,coeff_natDegree,map_pow,div_pow]
   field_simp
include K in
theorem fQN(hp:P≠0)(hd:0<P.natDegree)(hu:P.natDegree<2130706433)
  (β:Polynomial k):
  abZ P (tip P)=abZ (taylor β P) (tip P-β*fQO P):=by
 have hn:=fQP K hp hd hu
 have he:fQO (taylor β P)=fQO P:=by rw[fQO,natDegree_taylor,leadingCoeff_taylor,fQO]
 have hn':φ (fQO (taylor β P))≠0:=he.symm ▸ hn
 have hi:Function.Injective φ:=IsFractionRing.injective _ _
 have hl:φ P.leadingCoeff≠0:=map_ne_zero_iff _ hi |>.mpr (leadingCoeff_ne_zero.mpr hp)
 apply hi
 apply mul_right_cancel₀ hl
 have h:=fQL K hn' (tip P-β*fQO P)
 rw[leadingCoeff_taylor,natDegree_taylor,map_taylor,taylor_eval,he,map_sub,map_mul] at h
 rw[fQL K hn,h]
 rw[show(φ (tip P)-φ β*φ (fQO P))/φ (fQO P)+φ β=φ (tip P)/φ (fQO P) by field_simp;ring]
include K in
theorem fQM(hp:Irreducible P)(hd:2≤P.natDegree)
  (hu:P.natDegree<2130706433):abZ P (tip P)≠0:=by
 have hn:=fQP K hp.ne_zero (by omega) hu
 have hi:Function.Injective φ:=IsFractionRing.injective _ _
 have hm:=((prim hp (by omega)).irreducible_iff_irreducible_map_fraction_map (K:=K)).mp hp
 have hr:=roots_eq_zero_of_irreducible_of_natDegree_ne_one hm (by
  rw[natDegree_map_eq_of_injective hi];omega)
 intro hz
 have he:=fQL K hn (tip P)
 rw[hz,map_zero,zero_mul] at he
 have hh:=(mem_roots hm.ne_zero).mpr ((mul_eq_zero.mp he.symm).resolve_right (pow_ne_zero _ hn))
 rw[hr] at hh
 exact(Multiset.notMem_zero _ hh)
def fQH(α β:k)(P:Biv k):=
 if level α β 2 P=P.natDegree then level α β 1 P else 0
include K in
theorem fQK(hp:Irreducible P)(hd:2≤P.natDegree)
  (hu:P.natDegree<2130706433)(α β:k):
  (Polynomial.X-C α)^fQH α β P∣abZ P (tip P):=by
 unfold fQH
 split
 case isFalse=>rw[pow_zero];exact one_dvd _
 next h=>
  have hz:=dbR hp.ne_zero α β
  have ht:Polynomial.X-C α∣tip P-C β*fQO P:=by
   have he:(Polynomial.X-C α)^1∣(taylor (C β) P).coeff (P.natDegree-1):=
    fQQ h.ge le_rfl (by omega)
   rw[fQR (by omega),pow_one] at he
   rw[show tip P-C β*fQO P= -tr P (C β) by unfold tip tr fQO;ring]
   exact dvd_neg.mpr he
  rw[fQN K hp.ne_zero (by omega) hu,abZ,natDegree_taylor]
  apply dvd_add
  · apply dvd_sum
    intro i _
    apply dvd_mul_of_dvd_left
    have h₁:(Polynomial.X-C α)^(level α β 1 P-i)∣(taylor (C β) P).coeff i:=
     fQQ h.ge le_rfl (by omega)
    exact(pow_dvd_pow _ (by omega:level α β 1 P≤level α β 1 P-i+i)).trans
     (by rw[pow_add];exact mul_dvd_mul (dvd_mul_of_dvd_right h₁ _) (pow_dvd_pow_of_dvd ht _))
  · exact(pow_dvd_pow _ (hz.1.trans_eq h)).trans (pow_dvd_pow_of_dvd ht _)
theorem fQJ(hd:2≤P.natDegree){e:ℕ}
  (he:height D P=D*P.natDegree+e):
  (abZ P (tip P)).natDegree≤P.natDegree*(D+e):=by
 have hh:=height_le.mp he.le
 have hq:(tip P).natDegree≤D+e:=by
  rw[tip,natDegree_neg]
  by_cases hn:P.coeff (P.natDegree-1)=0
  · rw[hn,natDegree_zero];omega
  have ht:=hh _ hn
  rw[Nat.mul_sub,mul_one] at ht
  omega
 have hheel:(fQO P).natDegree≤e:=by
  by_cases hn:P.leadingCoeff=0
  · rw[fQO,hn,mul_zero,natDegree_zero];omega
  have hz:=hh P.natDegree (by rwa[coeff_natDegree])
  rw[coeff_natDegree] at hz
  rw[fQO]
  apply natDegree_mul_le.trans
  rw[natDegree_natCast]
  omega
 rw[abZ]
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
theorem fQI(hi:Function.Injective pin)(hp:Irreducible P)
  (hd:2≤P.natDegree)(hu:P.natDegree<2130706433){e:ℕ}
  (he:height D P=D*P.natDegree+e)(msg:ι→k):
  (∑i,fQH (pin i) (msg i) P)≤P.natDegree*(D+e):=by
 have hn:=fQM K hp hd hu
 have hs:=sum_le_sum (s:=univ) fun i _=>(le_rootMultiplicity_iff hn).mpr
  (fQK K hp hd hu (pin i) (msg i))
 exact hs.trans ((ce2.ce0.total hi hn).trans (fQJ hd he))
end aaa.bF1
end
end
section
noncomputable section
namespace aaa.bF1.c5K
open ce2.ce0 Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{P Q:Biv k}
 {D d a b p n c u t v w z:ℕ}{ι:Type} [Fintype ι]{pin msg:ι→k}
def dct(pin msg:ι→k)(a b p:ℕ)(P:Biv k):ℕ:=
 ∑i,(a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P+p*mid (pin i) (msg i) P)
theorem fRl(hp:P≠0)(hq:Q≠0)(pin msg:ι→k)(a b p:ℕ):
  dct pin msg a b p (P*Q)≤dct pin msg a b p P+dct pin msg a b p Q:=by
 unfold dct
 rw[←sum_add_distrib]
 apply sum_le_sum
 intro i _
 have h₁:=Nat.mul_le_mul_left a (dPW hp hq (pin i) (msg i) 1)
 have h₂:=Nat.mul_le_mul_left b (dPW hp hq (pin i) (msg i) 2)
 have h₃:=Nat.mul_le_mul_left p (t3X hp hq (pin i) (msg i))
 rw[mul_add] at h₁ h₂ h₃
 omega
theorem fRm(hi:Function.Injective pin)(hp:P≠0)(hd:P.natDegree=0)
  (ad3:a+2*b+3*p≤w)(D:ℕ)(msg:ι→k):
  dct pin msg a b p P≤w*height D P:=by
 have hh (i:ι):a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P+p*mid (pin i) (msg i) P ≤
   w*rootMultiplicity (pin i) P.leadingCoeff:=by
  let T:=taylor (C (msg i)) P
  have hc:T.coeff T.natDegree=P.leadingCoeff:=by rw[coeff_natDegree];exact leadingCoeff_taylor ..
  have ht:T.coeff T.natDegree≠0:=by rw[hc];exact leadingCoeff_ne_zero.mpr hp
  have h₁:=db3 ht (pin i) 1
  have h₂:=db3 ht (pin i) 2
  have h₃:=qsn ht (pin i)
  have he:T.natDegree=0:=(natDegree_taylor ..).trans hd
  rw[hc,he,add_zero,one_mul] at h₁
  rw[hc,he,add_zero] at h₂
  rw[hc,he,mul_zero,add_zero] at h₃
  refine(Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left a h₁) (Nat.mul_le_mul_left b h₂)) (Nat.mul_le_mul_left p h₃)).trans ?_
  rw[←mul_assoc b,mul_comm b 2,←mul_assoc p,mul_comm p 3,←add_mul,←add_mul]
  exact Nat.mul_le_mul_right _ ad3
 have hz:=sum_le_sum (s:=univ) (fun i _=>hh i)
 rw[←mul_sum] at hz
 refine hz.trans (Nat.mul_le_mul_left _ ((ce2.ce0.total hi
  (leadingCoeff_ne_zero.mpr hp)).trans ?_))
 have hl:P.coeff P.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hp
 have hs:=(height_le.mp (show height D P≤height D P from le_rfl)) _ hl
 rwa[coeff_natDegree,hd,mul_zero,add_zero] at hs
def aeQ(D d a b p w c u t v z:ℕ):Prop:=
 0<z∧u*(d+(d-1))+t*d≤z*w ∧
 u*(D*d*(d-1))+t*(d*D)+262144*v≤z*(c*d) ∧
 ∀x∈range (d+1), ∀y∈range (d+1),x≤y→y≤2*x →
  ∀q∈Icc (x+y) (min (3*x) (2*y)),
  z*(a*x+b*y+p*q)≤u*density x y q+t*(if y=d then x else 0)+v
instance (D d a b p w c u t v z:ℕ):Decidable (aeQ D d a b p w c u t v z):=by
 unfold aeQ
 infer_instance
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
include K in
theorem t4a(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:Irreducible P)(hd':2≤P.natDegree)(hu:P.natDegree<2130706433)
  (hr:aeQ D P.natDegree a b p w c u t v z)(msg:ι→k):
  dct pin msg a b p P+w*(D*P.natDegree)≤w*height D P+c*P.natDegree:=by
 have hd:0<P.natDegree:=by omega
 let d:=P.natDegree
 have ht:=t3V K hi hp hd hu D msg
 obtain⟨e,he⟩:=Nat.exists_eq_add_of_le (cfV hp.ne_zero D)
 have hh:(∑i,load (pin i) (msg i) P)≤D*d*(d-1)+(d+(d-1))*e:=by
  rw[he] at ht
  change _≤D*P.natDegree*(P.natDegree-1)+(P.natDegree+(P.natDegree-1))*e
  rw[mul_add] at ht
  have heq:(P.natDegree+(P.natDegree-1))*(D*P.natDegree)=
    D*(P.natDegree*P.natDegree)+D*P.natDegree*(P.natDegree-1):=by ring
  rw[heq] at ht
  omega
 obtain⟨hz,h₁,h₂,h₃⟩:=hr
 have cell (i:ι):
   z*(a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P+p*mid (pin i) (msg i) P) ≤
   u*load (pin i) (msg i) P+t*fQH (pin i) (msg i) P+v:=by
  have hs:=dbR hp.ne_zero (pin i) (msg i)
  have hy:=fQZ hp hd (pin i) (msg i)
  have hq:=qso hp.ne_zero (pin i) (msg i)
  exact h₃ _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega)) hs.1 hs.2 _
   (mem_Icc.mpr ⟨hq.1,le_min hq.2.1 hq.2.2⟩)
 have budget:=sum_le_sum (s:=univ) (fun i _=>cell i)
 rw[sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at budget
 have hl:dct pin msg a b p P≤w*e+c*d:=by
  apply le_of_mul_le_mul_left _ hz
  have hv:=Nat.mul_le_mul_left u hh
  rw[mul_add,←mul_assoc u (d+(d-1))] at hv
  have hh':=Nat.mul_le_mul_left t (fQI K hi hp hd' hu he msg)
  rw[mul_add,mul_add,←mul_assoc t P.natDegree e] at hh'
  have hc':=Nat.mul_le_mul_right e h₁
  rw[add_mul] at hc'
  rw[mul_add,←mul_assoc z w]
  unfold dct d at *
  omega
 rw[he,mul_add]
 unfold d at hl
 omega
structure Profile(D n a b p w c:ℕ):Prop where
 char:n<2130706433
 constant:a+2*b+3*p≤w
 rate:∀d,2≤d→d≤n→ ∃u t v z,aeQ D d a b p w c u t v z
abbrev Line(pin msg:ι→k) (D a b p w c:ℕ) (P:Biv k):=
 bF1.cfL pin msg D 0 (a+b+2*p) w c P
include K in
theorem fRe(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (h:Profile D n a b p w c)(hp:P≠0)(hdeg:P.natDegree≤n)
  (hl:Line pin msg D a b p w c P):
  dct pin msg a b p P+w*(D*P.natDegree)≤w*height D P+c*P.natDegree:=by
 induction P using WfDvdMonoid.induction_on_irreducible with
 | zero=>contradiction
 | unit G hu=>
  rw[natDegree_eq_zero_of_isUnit hu,mul_zero,mul_zero,mul_zero,add_zero,add_zero]
  exact fRm hi hp (natDegree_eq_zero_of_isUnit hu) h.constant D msg
 | mul P G hP hG ih=>
  rw[natDegree_mul hG.ne_zero hP] at hdeg ⊢
  have hgp:dct pin msg a b p G+w*(D*G.natDegree)≤w*height D G+c*G.natDegree:=by
   by_cases h₀:G.natDegree=0
   · rw[h₀,mul_zero,mul_zero,mul_zero,add_zero,add_zero]
     exact fRm hi hG.ne_zero h₀ h.constant D msg
   by_cases h₁:G.natDegree=1
   · rw[h₁,mul_one,mul_one]
     refine le_trans (Nat.add_le_add_right ?_ _) (hl G (dvd_mul_right ..) hG h₁)
     unfold dct bF1.dct
     apply sum_le_sum
     intro i _
     have hx:=Nat.mul_le_mul_left a (dbR hG.ne_zero (pin i) (msg i)).1
     have hq:=Nat.mul_le_mul_left p (qso hG.ne_zero (pin i) (msg i)).2.2
     rw[zero_mul,zero_add,add_mul,add_mul,mul_assoc 2 p,mul_left_comm 2 p]
     omega
   obtain⟨u,t,v,z,hr⟩:=h.rate G.natDegree (by omega) (by omega)
   exact t4a K hi hc hG (by omega) (lt_of_le_of_lt (by omega) h.char) hr msg
  have ht:=ih hP (by omega) (fun Q hq=>hl Q (dvd_mul_of_dvd_right hq _))
  have hh:=Nat.mul_le_mul_left w (fQX hG.ne_zero hP D)
  rw[mul_add] at hh
  rw[mul_add D,mul_add w,mul_add c]
  have:=fRl hG.ne_zero hP pin msg a b p
  omega
open aaa.adI abk.Geometry abk.agR abk.asb
open aeP Raw aae
variable{ν:Shape}{H:ahI k}{μ:ι→ℕ}
include K in
theorem deD(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (h:Profile D n a b p w c)(hf:fiber H ν≠0)(hd:H.totalDegree≤n+ν.degree)
  (hl:Line pin msg D a b p w c (fiber H ν))(hbc:w*D≤c)
  (hr:c2R pin msg μ H ν u)
  (hp:∀i,2*μ i+t≤2*ν.degree+mid (pin i) (msg i) (fiber H ν)):
  (a+b+2*p)*(∑i,μ i)+(b*((u+2)/3)+p*t)*262144+w*(D*H.totalDegree)
   ≤ w*Raw.altitude D H+(a+b+2*p)*ν.degree*262144+c*(H.totalDegree-ν.degree):=by
 let P:=fiber H ν
 have hs (i:ι):(a+b+2*p)*μ i+(b*((u+2)/3)+p*t) ≤
   (a+b+2*p)*ν.degree+(a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P+p*mid (pin i) (msg i) P):=by
  have h₁:=Nat.mul_le_mul_left a (hr i).1
  have h₂:=Nat.mul_le_mul_left b (hr i).2
  rw[mul_add] at h₁
  rw[mul_add,mul_add] at h₂
  have h₃:=Nat.mul_le_mul_left p (hp i)
  rw[mul_add,mul_add] at h₃
  simp only[add_mul,mul_assoc,mul_left_comm p 2] at h₃ ⊢
  unfold P
  omega
 have hj:=sum_le_sum (s:=univ) fun i _=>hs i
 rw[sum_add_distrib,sum_const,sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul,
   smul_eq_mul,←mul_sum,mul_comm 262144,mul_comm 262144] at hj
 have hdeg:=dem hf
 have hag:=fRe K hi hc h hf (by omega) hl
 obtain⟨e,he⟩:=Nat.exists_eq_add_of_le hdeg
 have hfib:=Nat.mul_le_mul_left w (fQ4 hf D)
 rw[mul_add] at hfib
 have hb:=Nat.mul_le_mul_right e hbc
 have htot:H.totalDegree-ν.degree=(fiber H ν).natDegree+e:=by omega
 have hmul:w*(D*H.totalDegree)=w*(D*(fiber H ν).natDegree)+w*(D*ν.degree)+w*D*e:=by
  rw[he];ring
 rw[htot,hmul,mul_add c]
 unfold dct at hag
 unfold P at hj
 omega
end aaa.bF1.c5K
end
end
section
noncomputable section
namespace aaa.bF1.bGQ
open c5K
open ce2.ce0 Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{P Q:Biv k}
 {D d a b p o f g n c u t v w z:ℕ}{ι:Type} [Fintype ι]{pin msg:ι→k}
def dct(pin msg:ι→k)(a b p o f g:ℕ)(P:Biv k):ℕ:=
 ∑i,(a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P+p*mid (pin i) (msg i) P+
    o*level (pin i) (msg i) 3 P+f*narrow (pin i) (msg i) P+g*level (pin i) (msg i) 4 P)
theorem fRl(hp:P≠0)(hq:Q≠0)(pin msg:ι→k)(a b p o f g:ℕ):
  dct pin msg a b p o f g (P*Q)≤dct pin msg a b p o f g P+dct pin msg a b p o f g Q:=by
 unfold dct
 rw[←sum_add_distrib]
 apply sum_le_sum
 intro i _
 have h₁:=Nat.mul_le_mul_left a (dPW hp hq (pin i) (msg i) 1)
 have h₂:=Nat.mul_le_mul_left b (dPW hp hq (pin i) (msg i) 2)
 have h₃:=Nat.mul_le_mul_left p (t3X hp hq (pin i) (msg i))
 have h₄:=Nat.mul_le_mul_left o (dPW hp hq (pin i) (msg i) 3)
 have h₅:=Nat.mul_le_mul_left f (ubh hp hq (pin i) (msg i))
 have h₆:=Nat.mul_le_mul_left g (dPW hp hq (pin i) (msg i) 4)
 rw[mul_add] at h₁ h₂ h₃ h₄ h₅ h₆
 omega
theorem fRm(hi:Function.Injective pin)(hp:P≠0)(hd:P.natDegree=0)
  (ad3:a+2*b+3*p+3*o+4*f+4*g≤w)(D:ℕ)(msg:ι→k):
  dct pin msg a b p o f g P≤w*height D P:=by
 have hh (i:ι):a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P+p*mid (pin i) (msg i) P+
    o*level (pin i) (msg i) 3 P+f*narrow (pin i) (msg i) P+g*level (pin i) (msg i) 4 P ≤
   w*rootMultiplicity (pin i) P.leadingCoeff:=by
  let T:=taylor (C (msg i)) P
  have hc:T.coeff T.natDegree=P.leadingCoeff:=by rw[coeff_natDegree];exact leadingCoeff_taylor ..
  have ht:T.coeff T.natDegree≠0:=by rw[hc];exact leadingCoeff_ne_zero.mpr hp
  have h₁:=db3 ht (pin i) 1
  have h₂:=db3 ht (pin i) 2
  have h₃:=qsn ht (pin i)
  have h₄:=db3 ht (pin i) 3
  have h₅:=qsr ht (pin i)
  have h₆:=db3 ht (pin i) 4
  have he:T.natDegree=0:=(natDegree_taylor ..).trans hd
  rw[hc,he,add_zero,one_mul] at h₁
  rw[hc,he,add_zero] at h₂
  rw[hc,he,mul_zero,add_zero] at h₃
  rw[hc,he,add_zero] at h₄ h₆
  rw[hc,he,mul_zero,add_zero] at h₅
  have h₇:=Nat.mul_le_mul_left a h₁
  have h₈:=Nat.mul_le_mul_left b h₂
  have h₉:=Nat.mul_le_mul_left p h₃
  have h₁₀:=Nat.mul_le_mul_left o h₄
  have h₁₁:=Nat.mul_le_mul_left f h₅
  have h₁₂:=Nat.mul_le_mul_left g h₆
  have h₁₃:=Nat.mul_le_mul_right (P.leadingCoeff.rootMultiplicity (pin i)) ad3
  simp only[add_mul,mul_assoc,mul_left_comm b 2,mul_left_comm p 3,mul_left_comm o 3,
   mul_left_comm f 4,mul_left_comm g 4] at h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
  omega
 have hz:=sum_le_sum (s:=univ) (fun i _=>hh i)
 rw[←mul_sum] at hz
 refine hz.trans (Nat.mul_le_mul_left _ ((ce2.ce0.total hi
  (leadingCoeff_ne_zero.mpr hp)).trans ?_))
 have hl:P.coeff P.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hp
 have hs:=(height_le.mp (show height D P≤height D P from le_rfl)) _ hl
 rwa[coeff_natDegree,hd,mul_zero,add_zero] at hs
def c2O(D d a b p o f g w c u t v z:ℕ):Prop:=
 0<z∧u*(2*d-2)+t*d≤z*w ∧
 u*(D*d*(d-1))+t*(d*D)+262144*v≤z*(c*d) ∧
 ∀x∈range (d+1), ∀y∈range (d+1),x≤y→y≤2*x →
  ∀q∈Icc (x+y) (min (3*x) (2*y)),
  ∀r∈Icc y (min d (3*y-q)), ∀s∈Icc (x+q) (min (4*x) (2*q-y)),
  ∀l∈Icc r (min d (2*r-y)),
  z*(a*x+b*y+p*q+o*r+f*s+g*l)≤u*density x y q r s l+t*(if l=d then x else 0)+v
instance (D d a b p o f g w c u t v z:ℕ):Decidable (c2O D d a b p o f g w c u t v z):=by
 unfold c2O
 infer_instance
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
def fQH(α β:k)(P:Biv k):=
 if level α β 4 P=P.natDegree then level α β 1 P else 0
include K in
theorem fQK(hp:Irreducible P)(hd:2≤P.natDegree)
  (hu:P.natDegree<2130706433)(α β:k):
  (Polynomial.X-C α)^fQH α β P∣abZ P (tip P):=by
 unfold fQH
 split
 case isFalse=>rw[pow_zero];exact one_dvd _
 next h=>
  have hz:=dbR hp.ne_zero α β
  have ht:Polynomial.X-C α∣tip P-C β*fQO P:=by
   have he:(Polynomial.X-C α)^1∣(taylor (C β) P).coeff (P.natDegree-1):=
    by
     by_cases hq:(taylor (C β) P).coeff (P.natDegree-1)=0
     · rw[hq];exact dvd_zero _
     have hz:=db3 hq α 4
     exact(le_rootMultiplicity_iff hq).mp (by omega)
   rw[fQR (by omega),pow_one] at he
   rw[show tip P-C β*fQO P= -tr P (C β) by unfold tip tr fQO;ring]
   exact dvd_neg.mpr he
  rw[fQN K hp.ne_zero (by omega) hu,abZ,natDegree_taylor]
  apply dvd_add
  · apply dvd_sum
    intro i _
    apply dvd_mul_of_dvd_left
    have h₁:(Polynomial.X-C α)^(level α β 1 P-i)∣(taylor (C β) P).coeff i:=
     fQQ (Nat.zero_le _) le_rfl (by omega)
    exact(pow_dvd_pow _ (by omega:level α β 1 P≤level α β 1 P-i+i)).trans
     (by rw[pow_add];exact mul_dvd_mul (dvd_mul_of_dvd_right h₁ _) (pow_dvd_pow_of_dvd ht _))
  · exact(pow_dvd_pow _ (hz.1.trans (fQZ hp (by omega) α β))).trans (pow_dvd_pow_of_dvd ht _)
include K in
theorem fQI(hi:Function.Injective pin)(hp:Irreducible P)
  (hd:2≤P.natDegree)(hu:P.natDegree<2130706433){e:ℕ}
  (he:height D P=D*P.natDegree+e)(msg:ι→k):
  (∑i,fQH (pin i) (msg i) P)≤P.natDegree*(D+e):=by
 have hn:=fQM K hp hd hu
 have hs:=sum_le_sum (s:=univ) fun i _=>(le_rootMultiplicity_iff hn).mpr
  (fQK K hp hd hu (pin i) (msg i))
 exact hs.trans ((ce2.ce0.total hi hn).trans (fQJ hd he))
include K in
theorem ubk(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:Irreducible P)(hd':2≤P.natDegree)(hu:P.natDegree<2130706433)
  (hr:c2O D P.natDegree a b p o f g w c u t v z)(msg:ι→k):
  dct pin msg a b p o f g P+w*(D*P.natDegree)≤w*height D P+c*P.natDegree:=by
 have hd:0<P.natDegree:=by omega
 let d:=P.natDegree
 obtain⟨e,he⟩:=Nat.exists_eq_add_of_le (cfV hp.ne_zero D)
 have hh:(∑i,load (pin i) (msg i) P)≤D*d*(d-1)+(2*d-2)*e:=
  qst K hi hp hd hu he msg
 obtain⟨hz,h₁,h₂,h₃⟩:=hr
 have cell (i:ι):
   z*(a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P+p*mid (pin i) (msg i) P+
    o*level (pin i) (msg i) 3 P+f*narrow (pin i) (msg i) P+g*level (pin i) (msg i) 4 P) ≤
   u*load (pin i) (msg i) P+t*fQH (pin i) (msg i) P+v:=by
  have hs:=dbR hp.ne_zero (pin i) (msg i)
  have hy:=fQZ hp hd (pin i) (msg i)
  have hq:=qso hp.ne_zero (pin i) (msg i)
  have h₄:=shape hp.ne_zero (pin i) (msg i)
  have h₅:=ubg hp hd (pin i) (msg i)
  exact h₃ _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega)) hs.1 hs.2 _
   (mem_Icc.mpr ⟨hq.1,le_min hq.2.1 hq.2.2⟩)
   _ (mem_Icc.mpr (by omega)) _ (mem_Icc.mpr (by omega)) _ (mem_Icc.mpr (by omega))
 have budget:=sum_le_sum (s:=univ) (fun i _=>cell i)
 rw[sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at budget
 have hl:dct pin msg a b p o f g P≤w*e+c*d:=by
  apply le_of_mul_le_mul_left _ hz
  have hv:=Nat.mul_le_mul_left u hh
  rw[mul_add,←mul_assoc u (2*d-2)] at hv
  have hh':=Nat.mul_le_mul_left t (fQI K hi hp hd' hu he msg)
  rw[mul_add,mul_add,←mul_assoc t P.natDegree e] at hh'
  have hc':=Nat.mul_le_mul_right e h₁
  rw[add_mul] at hc'
  rw[mul_add,←mul_assoc z w]
  unfold dct d at *
  omega
 rw[he,mul_add]
 unfold d at hl
 omega
structure Net(D n a b p o f g w c:ℕ):Prop where
 char:n<2130706433
 constant:a+2*b+3*p+3*o+4*f+4*g≤w
 rate:∀d,2≤d→d≤n→ ∃u t v z,c2O D d a b p o f g w c u t v z
abbrev Line(pin msg:ι→k) (D a b p o f g w c:ℕ) (P:Biv k):=
 bF1.cfL pin msg D 0 (a+b+2*p+o+3*f+g) w c P
include K in
theorem ubj(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (h:Net D n a b p o f g w c)(hp:P≠0)(hdeg:P.natDegree≤n)
  (hl:Line pin msg D a b p o f g w c P):
  dct pin msg a b p o f g P+w*(D*P.natDegree)≤w*height D P+c*P.natDegree:=by
 induction P using WfDvdMonoid.induction_on_irreducible with
 | zero=>contradiction
 | unit G hu=>
  rw[natDegree_eq_zero_of_isUnit hu,mul_zero,mul_zero,mul_zero,add_zero,add_zero]
  exact fRm hi hp (natDegree_eq_zero_of_isUnit hu) h.constant D msg
 | mul P G hP hG ih=>
  rw[natDegree_mul hG.ne_zero hP] at hdeg ⊢
  have hgp:dct pin msg a b p o f g G+w*(D*G.natDegree)≤w*height D G+c*G.natDegree:=by
   by_cases h₀:G.natDegree=0
   · rw[h₀,mul_zero,mul_zero,mul_zero,add_zero,add_zero]
     exact fRm hi hG.ne_zero h₀ h.constant D msg
   by_cases h₁:G.natDegree=1
   · rw[h₁,mul_one,mul_one]
     refine le_trans (Nat.add_le_add_right ?_ _) (hl G (dvd_mul_right ..) hG h₁)
     unfold dct bF1.dct
     apply sum_le_sum
     intro i _
     have hx:=Nat.mul_le_mul_left a (dbR hG.ne_zero (pin i) (msg i)).1
     have hq:=Nat.mul_le_mul_left p (qso hG.ne_zero (pin i) (msg i)).2.2
     have hty:=shape hG.ne_zero (pin i) (msg i)
     have hy:=ubg hG (by omega) (pin i) (msg i)
     have ho:=Nat.mul_le_mul_left o
      (show level (pin i) (msg i) 3 G≤level (pin i) (msg i) 2 G by omega)
     have hf:=Nat.mul_le_mul_left f
      (show narrow (pin i) (msg i) G≤3*level (pin i) (msg i) 2 G by
       have:=qso hG.ne_zero (pin i) (msg i);omega)
     have hg:=Nat.mul_le_mul_left g
      (show level (pin i) (msg i) 4 G≤level (pin i) (msg i) 2 G by omega)
     simp only[zero_mul,zero_add,add_mul,mul_assoc,mul_left_comm p 2,mul_left_comm f 3] at hq hf ⊢
     omega
   obtain⟨u,t,v,z,hr⟩:=h.rate G.natDegree (by omega) (by omega)
   exact ubk K hi hc hG (by omega) (lt_of_le_of_lt (by omega) h.char) hr msg
  have ht:=ih hP (by omega) (fun Q hq=>hl Q (dvd_mul_of_dvd_right hq _))
  have hh:=Nat.mul_le_mul_left w (fQX hG.ne_zero hP D)
  rw[mul_add] at hh
  rw[mul_add D,mul_add w,mul_add c]
  have:=fRl hG.ne_zero hP pin msg a b p o f g
  omega
open aaa.adI abk.Geometry abk.agR abk.asb
open aeP Raw aae
variable{o₀ f₀ g₀:ℕ}{ν:Shape}{H:ahI k}{μ:ι→ℕ}
include K in
theorem c2U(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (h:Net D n a b p o f g w c)(hf:fiber H ν≠0)(hd:H.totalDegree≤n+ν.degree)
  (hl:Line pin msg D a b p o f g w c (fiber H ν))(hbc:w*D≤c)
  (hr:c2R pin msg μ H ν u)
  (hp:∀i,2*μ i+t≤2*ν.degree+mid (pin i) (msg i) (fiber H ν))
  (ho:∀i,μ i+o₀≤ν.degree+level (pin i) (msg i) 3 (fiber H ν))
  (hf':∀i,3*μ i+f₀≤3*ν.degree+narrow (pin i) (msg i) (fiber H ν))
  (hg:∀i,μ i+g₀≤ν.degree+level (pin i) (msg i) 4 (fiber H ν)):
  (a+b+2*p+o+3*f+g)*(∑i,μ i)+(b*((u+2)/3)+p*t+o*o₀+f*f₀+g*g₀)*262144+w*(D*H.totalDegree)
   ≤ w*Raw.altitude D H+(a+b+2*p+o+3*f+g)*ν.degree*262144+c*(H.totalDegree-ν.degree):=by
 let P:=fiber H ν
 have hs (i:ι):(a+b+2*p+o+3*f+g)*μ i+(b*((u+2)/3)+p*t+o*o₀+f*f₀+g*g₀) ≤
   (a+b+2*p+o+3*f+g)*ν.degree+(a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P+p*mid (pin i) (msg i) P+
    o*level (pin i) (msg i) 3 P+f*narrow (pin i) (msg i) P+g*level (pin i) (msg i) 4 P):=by
  have h₁:=Nat.mul_le_mul_left a (hr i).1
  have h₂:=Nat.mul_le_mul_left b (hr i).2
  rw[mul_add] at h₁
  rw[mul_add,mul_add] at h₂
  have h₃:=Nat.mul_le_mul_left p (hp i)
  rw[mul_add,mul_add] at h₃
  have h₄:=Nat.mul_le_mul_left o (ho i)
  have h₅:=Nat.mul_le_mul_left f (hf' i)
  have h₆:=Nat.mul_le_mul_left g (hg i)
  simp only[mul_add] at h₄ h₅ h₆
  simp only[add_mul,mul_assoc,mul_left_comm p 2,mul_left_comm f 3] at h₃ h₅ ⊢
  unfold P
  omega
 have hj:=sum_le_sum (s:=univ) fun i _=>hs i
 rw[sum_add_distrib,sum_const,sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul,
   smul_eq_mul,←mul_sum,mul_comm 262144,mul_comm 262144] at hj
 have hdeg:=dem hf
 have hag:=ubj K hi hc h hf (by omega) hl
 obtain⟨e,he⟩:=Nat.exists_eq_add_of_le hdeg
 have hfib:=Nat.mul_le_mul_left w (fQ4 hf D)
 rw[mul_add] at hfib
 have hb:=Nat.mul_le_mul_right e hbc
 have htot:H.totalDegree-ν.degree=(fiber H ν).natDegree+e:=by omega
 have hmul:w*(D*H.totalDegree)=w*(D*(fiber H ν).natDegree)+w*(D*ν.degree)+w*D*e:=by
  rw[he];ring
 rw[htot,hmul,mul_add c]
 unfold dct at hag
 unfold P at hj
 omega
end aaa.bF1.bGQ
end
end
end
section
namespace aaa.adI.c2Q.dFm
private def m9w(b:ℕ):ℕ→ℕ→ℕ
 | 0,_=>0
 | n+1,t=>t%(1 <<< b)+(m9w b n (t >>> b) <<< 45)
def m9v(b n t:ℕ):ℤ:=
 let bnG:=(((1 <<< (45*n))-1)/35184372088831) <<< (b-1)
 Int.subNatNat (m9w b n t) bnG
end aaa.adI.c2Q.dFm
end
section
set_option backward.isDefEq.respectTransparency false
section
namespace aaa.adI.c2Q.dFm
private def naP(t:ℕ):ℤ:=
 (if t<33 then
 (if t<3 then
 (if t<1 then
 (if t=0 then m9v 7 12 0x8326dde93276f6934adc3 else 0) else
 (if t<2 then
 (if t=1 then m9v 6 11 0x219ee9e1b7ea66ce3 else 0) else
 (if t=2 then m9v 5 10 0x235ac25dcc773 else 0))) else
 (if t<4 then
 (if t=3 then m9v 5 9 0x119c213cc271 else 0) else
 (if t<32 then
 (if t=4 then m9v 4 8 0x9888c888 else 0) else
 (if t=32 then m9v 5 7 0x46d995b93 else 0)))) else
 (if t<64 then
 (if t<34 then
 (if t=33 then m9v 4 6 0x9ca9fb else 0) else
 (if t<35 then
 (if t=34 then m9v 3 5 0x5d35 else 0) else
 (if t=35 then m9v 2 4 0xea else 0))) else
 (if t<65 then
 (if t=64 then m9v 3 3 0x17f else 0) else
 (if t<96 then
 (if t=65 then 35184372088833 else 0) else
 (if t=96 then 1 else 0)))))
theorem dFy:Has 9 0:=
 m9x (p:=naP) (by decide+kernel)
end aaa.adI.c2Q.dFm
end
section
namespace aaa.adI.c2Q.dFm
private def naQ(t:ℕ):ℤ:=
 (if t<36 then
 (if t<5 then
 (if t<2 then
 (if t<1 then
 (if t=0 then m9v 10 12 0x7e1b84a1106e1b8260506e1704a1e8 else 0) else
 (if t=1 then m9v 10 12 0x7fdf06d180719f05e0f86e23490258 else 0)) else
 (if t<3 then
 (if t=2 then m9v 8 11 0x7e6c4d627e5a125bc2e3ca else 0) else
 (if t<4 then
 (if t=3 then m9v 7 10 0x1eb47101d24716b35b else 0) else
 (if t=4 then m9v 4 4 0xc828 else 0)))) else
 (if t<33 then
 (if t<6 then
 (if t=5 then m9v 4 8 0x788cc606 else 0) else
 (if t<32 then
 (if t=6 then m9v 3 9 0x3526bb6 else 0) else
 (if t=32 then m9v 9 12 0x7fbd9bcd4783c14476713d5d919 else 0))) else
 (if t<34 then
 (if t=33 then m9v 7 11 0xfdc2e6cf93025b7b566 else 0) else
 (if t<35 then
 (if t=34 then m9v 6 10 0x7dc7607116efd70 else 0) else
 (if t=35 then m9v 3 4 0xb0c else 0))))) else
 (if t<96 then
 (if t<65 then
 (if t<64 then
 (if t=36 then m9v 4 5 0x99636 else 0) else
 (if t=64 then m9v 6 7 0x1e4886a496c else 0)) else
 (if t<66 then
 (if t=65 then m9v 5 6 0x1ca75b17 else 0) else
 (if t<67 then
 (if t=66 then m9v 1 2 0x1 else 0) else
 (if t=67 then m9v 2 3 0x11 else 0)))) else
 (if t<514 then
 (if t<512 then
 (if t=96 then 1 else 0) else
 (if t<513 then
 (if t=512 then m9v 8 12 0x7f765e54707540236c756c8a else 0) else
 (if t=513 then m9v 7 11 0xfdc2e6cfd8166552dd7 else 0))) else
 (if t<544 then
 (if t=514 then m9v 5 10 0x1ec6c1c7667d9 else 0) else
 (if t<545 then
 (if t=544 then m9v 5 7 0x3d246ca55 else 0) else
 (if t=545 then m9v 4 6 0x757bcb else 0))))))
theorem dFz:Has 9 1:=
 m9x (p:=naQ) (by decide+kernel)
end aaa.adI.c2Q.dFm
end
section
namespace aaa.adI.c2Q.dFm
private def naR(t:ℕ):ℤ:=
 (if t<64 then
 (if t<7 then
 (if t<3 then
 (if t<1 then
 (if t=0 then m9v 11 12 0x8393630e5e08d9002003b8890dc104358 else 0) else
 (if t<2 then
 (if t=1 then m9v 9 12 0x83ce319708740200c880390b0c8 else 0) else
 (if t=2 then m9v 6 12 0x867ba04a7f201359e0 else 0))) else
 (if t<5 then
 (if t<4 then
 (if t=3 then m9v 6 11 0x2196461b494120b66 else 0) else
 (if t=4 then m9v 8 11 0x84949c846c3c50705c587a else 0)) else
 (if t<6 then
 (if t=5 then m9v 8 11 0x84949c876c3c507c564876 else 0) else
 (if t=6 then m9v 6 11 0x2196685b49a8913df else 0)))) else
 (if t<35 then
 (if t<33 then
 (if t<32 then
 (if t=7 then m9v 6 11 0x1f696727f3a8aad67 else 0) else
 (if t=32 then m9v 9 12 0x83cdf197e8e40200e487374dacf else 0)) else
 (if t<34 then
 (if t=33 then m9v 6 12 0x868d2f8219145a331a else 0) else
 (if t=34 then m9v 5 9 0xf6c22e1d7b6 else 0))) else
 (if t<37 then
 (if t<36 then
 (if t=35 then m9v 6 11 0x2196785b3d46576e2 else 0) else
 (if t=36 then m9v 6 11 0x2196789b3d47d449f else 0)) else
 (if t<38 then
 (if t=37 then m9v 3 6 0x2ea9d else 0) else
 (if t=38 then m9v 4 7 0x9cc8ac9 else 0))))) else
 (if t<513 then
 (if t<67 then
 (if t<65 then
 (if t=64 then m9v 6 12 0x868d7496081a81c219 else 0) else
 (if t<66 then
 (if t=65 then m9v 4 5 0x64acb else 0) else
 (if t=66 then m9v 4 4 0x68cb else 0))) else
 (if t<97 then
 (if t<96 then
 (if t=67 then m9v 2 3 0x1b else 0) else
 (if t=96 then 1 else 0)) else
 (if t<512 then
 (if t=97 then 35184372088833 else 0) else
 (if t=512 then m9v 9 12 0x83cdf197e8e40208f18937cfad3 else 0)))) else
 (if t<544 then
 (if t<515 then
 (if t<514 then
 (if t=513 then m9v 6 12 0x868d2f82195a6e1359 else 0) else
 (if t=514 then m9v 5 9 0xf6c2303cf33 else 0)) else
 (if t<516 then
 (if t=515 then m9v 6 11 0x2196785b3d46d761f else 0) else
 (if t=516 then m9v 6 11 0x2196789b3d37d649d else 0))) else
 (if t<546 then
 (if t<545 then
 (if t=544 then m9v 6 12 0x868d7496085e89c319 else 0) else
 (if t=545 then m9v 3 5 0x3575 else 0)) else
 (if t<1024 then
 (if t=546 then m9v 3 4 0x735 else 0) else
 (if t=1024 then m9v 6 12 0x868d749608a291c41a else 0))))))
theorem dFA:Has 9 2:=
 m9x (p:=naR) (by decide+kernel)
end aaa.adI.c2Q.dFm
end
section
namespace aaa.adI.c2Q.dFm
private def m9H(t:ℕ):ℤ:=
 (if t<33 then
 (if t<3 then
 (if t<1 then
 (if t=0 then m9v 8 14 0x818aa3b299828abce4a899bc8f8a else 0) else
 (if t<2 then
 (if t=1 then m9v 7 13 0x419152842833f75f8f867c7 else 0) else
 (if t=2 then m9v 6 12 0x866a62822c3686ebe4 else 0))) else
 (if t<5 then
 (if t<4 then
 (if t=3 then m9v 5 11 0x46928427d84ff1 else 0) else
 (if t=4 then m9v 4 10 0x9a888c88e8 else 0)) else
 (if t<32 then
 (if t=5 then m9v 2 9 0x3aaaa else 0) else
 (if t=32 then m9v 6 8 0x867ba79f59e7 else 0)))) else
 (if t<64 then
 (if t<34 then
 (if t=33 then m9v 5 7 0x46b58e6f4 else 0) else
 (if t<35 then
 (if t=34 then m9v 4 6 0x9b8af9 else 0) else
 (if t=35 then m9v 3 5 0x593c else 0))) else
 (if t<66 then
 (if t<65 then
 (if t=64 then m9v 4 4 0x9cac else 0) else
 (if t=65 then m9v 3 3 0x175 else 0)) else
 (if t<96 then
 (if t=66 then 35184372088832 else 0) else
 (if t=96 then 1 else 0)))))
theorem dFo:Has 10 0:=
 m9x (p:=m9H) (by decide+kernel)
end aaa.adI.c2Q.dFm
end
section
namespace aaa.adI.c2Q.dFm
private def m9I(t:ℕ):ℤ:=
 (if t<64 then
 (if t<6 then
 (if t<3 then
 (if t<1 then
 (if t=0 then m9v 11 14 0x1fbba658a8f98fbee74c7903e29863e791bcba6 else 0) else
 (if t<2 then
 (if t=1 then m9v 10 14 0x7fdee6752e59dee7b94c0b0e06bcbc5e5be else 0) else
 (if t=2 then m9v 9 13 0xfe74ab942ee7f350d89875971630e else 0))) else
 (if t<4 then
 (if t=3 then m9v 8 12 0x7d685475807a76837d3662a6 else 0) else
 (if t<5 then
 (if t=4 then m9v 6 11 0x1c51d820b2f80b771 else 0) else
 (if t=5 then m9v 4 9 0x988838dd3 else 0)))) else
 (if t<34 then
 (if t<32 then
 (if t=6 then m9v 5 10 0x2318418785e69 else 0) else
 (if t<33 then
 (if t=32 then m9v 9 14 0x1fef56aae9aefc7721018885784162be else 0) else
 (if t=33 then m9v 8 13 0x7f7766677c7e6224426b1b546b else 0))) else
 (if t<36 then
 (if t<35 then
 (if t=34 then m9v 6 12 0x7d951d81c4977404e3 else 0) else
 (if t=35 then m9v 4 11 0x75788bc839a else 0)) else
 (if t<37 then
 (if t=36 then m9v 3 5 0x39f9 else 0) else
 (if t=37 then m9v 3 6 0x1a9aa else 0))))) else
 (if t<512 then
 (if t<67 then
 (if t<65 then
 (if t=64 then m9v 8 8 0x7e705c6c6b3c6866 else 0) else
 (if t<66 then
 (if t=65 then m9v 5 7 0x390a68549 else 0) else
 (if t=66 then 35184372088830 else 0))) else
 (if t<96 then
 (if t=67 then m9v 2 3 0x3d else 0) else
 (if t<97 then
 (if t=96 then m9v 5 4 0x69daa else 0) else
 (if t=97 then (-1) else 0)))) else
 (if t<515 then
 (if t<513 then
 (if t=512 then m9v 9 14 0x1fef56aae9aefc7a2b8c0b26ca39b6e8 else 0) else
 (if t<514 then
 (if t=513 then m9v 7 13 0x3f6e993bc7eb82966e2d33a else 0) else
 (if t=514 then m9v 6 12 0x7d951d81e69c7cd5a8 else 0))) else
 (if t<545 then
 (if t<544 then
 (if t=515 then m9v 4 11 0x75788bc836d else 0) else
 (if t=544 then m9v 6 8 0x7d83965c2555 else 0)) else
 (if t<576 then
 (if t=545 then m9v 4 7 0x7457256 else 0) else
 (if t=576 then m9v 3 4 0x65a else 0))))))
theorem dFp:Has 10 1:=
 m9x (p:=m9I) (by decide+kernel)
end aaa.adI.c2Q.dFm
end
section
namespace aaa.adI.c2Q.dFm
private def m9J(t:ℕ):ℤ:=
 (if t<66 then
 (if t<32 then
 (if t<4 then
 (if t<2 then
 (if t<1 then
 (if t=0 then m9v 12 14 0x824968cbfe54ad08488008b49c28b469847c77963e else 0) else
 (if t=1 then m9v 12 14 0x80886c9b0a7c9208247705c0578728608380728668 else 0)) else
 (if t<3 then
 (if t=2 then m9v 11 14 0x200c188e92e225408750a211c3485f8701bc340 else 0) else
 (if t=3 then m9v 7 13 0x43a57a23a6a60e145488d2f else 0))) else
 (if t<6 then
 (if t<5 then
 (if t=4 then m9v 9 10 0x1f8f88c5e35928a67021f33 else 0) else
 (if t=5 then m9v 9 9 0xfc8a59319289e65a2928 else 0)) else
 (if t<7 then
 (if t=6 then m9v 7 10 0x20c08952c449d9224a else 0) else
 (if t<8 then
 (if t=7 then m9v 6 11 0x218a174e0127976a1 else 0) else
 (if t=8 then m9v 5 12 0x8d290830ccc71b8 else 0))))) else
 (if t<36 then
 (if t<34 then
 (if t<33 then
 (if t=32 then m9v 10 14 0x82257ce3b4b2216781a0701f05404c6c140 else 0) else
 (if t=33 then m9v 10 14 0x80612946808f2087493e461aa5ccbc6dd8d else 0)) else
 (if t<35 then
 (if t=34 then m9v 7 13 0x4299564406a48520481d329 else 0) else
 (if t=35 then m9v 8 10 0x7f7e89adc08d9cc88492 else 0))) else
 (if t<38 then
 (if t<37 then
 (if t=36 then m9v 7 9 0x3f91a3c50b1f2450 else 0) else
 (if t=37 then m9v 5 8 0x8d6d1af234 else 0)) else
 (if t<64 then
 (if t=38 then m9v 5 8 0x7a8cc839d1 else 0) else
 (if t<65 then
 (if t=64 then m9v 8 14 0x818caec4a184765a5872591a6a4f else 0) else
 (if t=65 then m9v 7 13 0x418d2e3417499032606da30 else 0)))))) else
 (if t<515 then
 (if t<97 then
 (if t<68 then
 (if t<67 then
 (if t=66 then m9v 6 8 0x8aaba29b0823 else 0) else
 (if t=67 then m9v 5 8 0x96bd4b7e54 else 0)) else
 (if t<96 then
 (if t=68 then m9v 3 4 0xba5 else 0) else
 (if t=96 then m9v 4 3 0x582 else 0))) else
 (if t<512 then
 (if t<128 then
 (if t=97 then (-1) else 0) else
 (if t=128 then 35184372088831 else 0)) else
 (if t<513 then
 (if t=512 then m9v 10 14 0x82257ce3b4b221677da0739fe540686f955 else 0) else
 (if t<514 then
 (if t=513 then m9v 10 14 0x80612946808f20874d4449db85ccc870d96 else 0) else
 (if t=514 then m9v 8 13 0x828c958880744d45655f3d6b69 else 0))))) else
 (if t<546 then
 (if t<544 then
 (if t<516 then
 (if t=515 then m9v 7 10 0x1fbe8d7b5caa7c21cd else 0) else
 (if t=516 then m9v 7 9 0x3f8b671cb9f922ca else 0)) else
 (if t<545 then
 (if t=544 then m9v 8 14 0x818caec4a184765b5d7759246f59 else 0) else
 (if t=545 then m9v 7 13 0x418d2e34174990b55e6dbb3 else 0))) else
 (if t<576 then
 (if t<547 then
 (if t=546 then m9v 5 8 0x8d6f19e212 else 0) else
 (if t=547 then m9v 4 8 0x9dfabf9a else 0)) else
 (if t<1024 then
 (if t=576 then m9v 2 3 0x18 else 0) else
 (if t<1025 then
 (if t=1024 then m9v 8 14 0x818caec4a184765c627c592c7460 else 0) else
 (if t=1025 then m9v 7 13 0x418d2e34174991385c69d34 else 0)))))))
theorem dFq:Has 10 2:=
 m9x (p:=m9J) (by decide+kernel)
end aaa.adI.c2Q.dFm
end
section
namespace aaa.adI.c2Q.dFm
private def m9K(t:ℕ):ℤ:=
 (if t<68 then
 (if t<33 then
 (if t<5 then
 (if t<2 then
 (if t<1 then
 (if t=0 then m9v 11 14 0x205c69b0d9c6acc1b83d5a37c48ca09cd1fdcfa else 0) else
 (if t=1 then m9v 9 14 0x1ecc14ecf369246085874dc805458345 else 0)) else
 (if t<3 then
 (if t=2 then m9v 11 14 0x1f6b7c5a0cb21b41c750980f83a0738c61dc3e8 else 0) else
 (if t<4 then
 (if t=3 then m9v 10 14 0x7c5974112e8020e704c5171cf65ce8759c1 else 0) else
 (if t=4 then m9v 9 14 0x1f4d64d299f502741fcb11d5c0b5faba else 0)))) else
 (if t<8 then
 (if t<6 then
 (if t=5 then m9v 9 9 0xfc803da01466c1fa28c4 else 0) else
 (if t<7 then
 (if t=6 then m9v 8 10 0x7d7c807a88b6662a9454 else 0) else
 (if t=7 then m9v 8 14 0x7d6b4d51747f74443e8e65348962 else 0))) else
 (if t<9 then
 (if t=8 then m9v 8 14 0x7d6b4e537781723e3886643e876a else 0) else
 (if t<32 then
 (if t=9 then m9v 7 14 0x214fcfa2640874b76c608e9af else 0) else
 (if t=32 then m9v 9 13 0x1079c632e10e7c462e108a0751d148 else 0))))) else
 (if t<38 then
 (if t<35 then
 (if t<34 then
 (if t=33 then m9v 9 14 0x1f2d04bb22550e6e97c86eb6b295c8f2 else 0) else
 (if t=34 then m9v 9 14 0x1f2cf45a8609087119c74f960969e2d2 else 0)) else
 (if t<36 then
 (if t=35 then m9v 9 14 0x1faeb66b4dfb027a2f55919691f206d0 else 0) else
 (if t<37 then
 (if t=36 then m9v 8 9 0x7f807a80a668348c5c else 0) else
 (if t=37 then m9v 7 10 0x1fbf80f61d768624ab else 0)))) else
 (if t<65 then
 (if t<39 then
 (if t=38 then m9v 6 14 0x7d93d072070c2a45c78d6 else 0) else
 (if t<64 then
 (if t=39 then m9v 5 8 0x7b2185128b else 0) else
 (if t=64 then m9v 6 14 0x7da62ad6468b52575f69c else 0))) else
 (if t<66 then
 (if t=65 then m9v 8 14 0x7e725f678483774f468f602c8161 else 0) else
 (if t<67 then
 (if t=66 then m9v 8 14 0x7f796f717f817c67649566378662 else 0) else
 (if t=67 then m9v 7 7 0xf6051686e32e else 0)))))) else
 (if t<517 then
 (if t<128 then
 (if t<97 then
 (if t<96 then
 (if t=68 then m9v 5 7 0x3e156964a else 0) else
 (if t=96 then m9v 7 7 0xf604f687e32e else 0)) else
 (if t<98 then
 (if t=97 then m9v 7 7 0xf604f687e330 else 0) else
 (if t<99 then
 (if t=98 then m9v 5 7 0x3e156124a else 0) else
 (if t=99 then m9v 3 6 0x1ab9d else 0)))) else
 (if t<514 then
 (if t<512 then
 (if t=128 then m9v 5 7 0x3e156166a else 0) else
 (if t<513 then
 (if t=512 then m9v 9 13 0x1079c632e10e7c456e1159c711e546 else 0) else
 (if t=513 then m9v 9 14 0x1f2d04bb22550e6e98486e36faf5caff else 0))) else
 (if t<515 then
 (if t=514 then m9v 9 14 0x1f2cf45a860908711ac74e768a11dae6 else 0) else
 (if t<516 then
 (if t=515 then m9v 8 14 0x7d6b4d537d8274412c8562287d65 else 0) else
 (if t=516 then m9v 7 9 0x3f80f6055686232e else 0))))) else
 (if t<547 then
 (if t<544 then
 (if t<518 then
 (if t=517 then m9v 5 10 0x1ef83e7b58288 else 0) else
 (if t=518 then m9v 6 14 0x7d93d072070e29c6d57de else 0)) else
 (if t<545 then
 (if t=544 then m9v 6 14 0x7da62ad6468c5208ae6a6 else 0) else
 (if t<546 then
 (if t=545 then m9v 7 14 0x1f323e9e2436e483415831eb1 else 0) else
 (if t=546 then m9v 7 14 0x1fb95ec5fc178a924664620b2 else 0)))) else
 (if t<1024 then
 (if t<576 then
 (if t=547 then m9v 5 7 0x3e1660e4a else 0) else
 (if t<577 then
 (if t=576 then m9v 5 7 0x3e156164a else 0) else
 (if t=577 then m9v 5 7 0x3e156164b else 0))) else
 (if t<1025 then
 (if t=1024 then m9v 6 14 0x7da62ad6468c5208f272a else 0) else
 (if t<1026 then
 (if t=1025 then m9v 7 14 0x1f323e9e2436e503386885dbb else 0) else
 (if t=1026 then m9v 6 14 0x7d93d17e170c11c68e79c else 0)))))))
theorem dFr:Has 10 3:=
 m9x (p:=m9K) (by decide+kernel)
end aaa.adI.c2Q.dFm
end
end
section
set_option backward.isDefEq.respectTransparency false
section
namespace aaa.adI.c2Q.dFm
private def naJ(t:ℕ):ℤ:=
 (if t<39 then
 (if t<8 then
 (if t<4 then
 (if t<2 then
 (if t<1 then
 (if t=0 then m9v 14 33 0x2001804607786ea3a7918a2ca833201180460dd918aaf5b7ca85e8772011819a3a7afd30bca53216583fe594a5324a681560ee894e0ff80ce011 else 0) else
 (if t=1 then m9v 12 32 0x80180f85a9139c297a88c80f80181d8f2b75e12cde96c81180e8d7c14ffce0493583fa14cecb668558629638d7823811 else 0)) else
 (if t<3 then
 (if t=2 then m9v 11 31 0x100606c419392da2dc0d80100a12ce1c99a6685c1180308e90756f3b41605ca1c9d9622ac2197d2be0b411 else 0) else
 (if t=3 then m9v 10 30 0x8060b8b24d8de0b8020080e29adb3bae611802038e726fd2d580623b9b7c9560895a8783211 else 0))) else
 (if t<6 then
 (if t<5 then
 (if t=4 then m9v 9 29 0x10184c6e3d0980402010494df6ed11804020d4af36960104a174aab018ed7e0b11 else 0) else
 (if t=5 then m9v 8 28 0x81878e878080808085a5c2918080808ad0f580808adad58085b78191 else 0)) else
 (if t<7 then
 (if t=6 then m9v 8 27 0x8185858080808080869d91808080808fc580808094d580808f8086 else 0) else
 (if t=7 then m9v 7 26 0x20c3810204081023d18102040815604081031c08102040 else 0)))) else
 (if t<35 then
 (if t<33 then
 (if t<32 then
 (if t=8 then m9v 5 25 0x11842108421884210842108421084210 else 0) else
 (if t=32 then m9v 11 24 0x80303a26cd2a4d31218c0281d232fc710bd51521fd88dbf69211c62a3123211c0e else 0)) else
 (if t<34 then
 (if t=33 then m9v 10 23 0x201832369c2698920280617a3349c9e4782e77d672288e21a5a7285a0e else 0) else
 (if t=34 then m9v 9 22 0x2030a91cca33028040a3972d04ea031ac3ee24708a2562190e else 0))) else
 (if t<37 then
 (if t<36 then
 (if t=35 then m9v 8 21 0x81889490828080839dcaad8083a7e6a38197be858e else 0) else
 (if t=36 then m9v 7 20 0x831a4c28102044b5820408db31c089920ce else 0)) else
 (if t<38 then
 (if t=37 then m9v 7 19 0x10624281020408b4e040812b1c0812a045 else 0) else
 (if t=38 then m9v 5 18 0x2328421085a10843f084210 else 0))))) else
 (if t<97 then
 (if t<67 then
 (if t<65 then
 (if t<64 then
 (if t=39 then m9v 2 17 0x3aaaaaaaa else 0) else
 (if t=64 then m9v 9 16 0x80c2e594d9bc2e174dd2dba1721b750a2d0b else 0)) else
 (if t<66 then
 (if t=65 then m9v 8 15 0x81899b9e898191c1c68b88b2b38c8b else 0) else
 (if t=66 then m9v 7 14 0x20c79d1e042a79e5c1a3922cb else 0))) else
 (if t<69 then
 (if t<68 then
 (if t=67 then m9v 6 13 0x219658208f1ae08f586b else 0) else
 (if t=68 then m9v 5 12 0x8ce108537085a14 else 0)) else
 (if t<96 then
 (if t=69 then m9v 4 11 0x98888d88888 else 0) else
 (if t=96 then m9v 7 10 0x20c8a942148c162648 else 0)))) else
 (if t<128 then
 (if t<99 then
 (if t<98 then
 (if t=97 then m9v 6 9 0x219a98a1af1968 else 0) else
 (if t=98 then m9v 5 8 0x8d25096a38 else 0)) else
 (if t<100 then
 (if t=99 then m9v 3 7 0x1749e7 else 0) else
 (if t=100 then m9v 2 6 0xeaa else 0))) else
 (if t<130 then
 (if t<129 then
 (if t=128 then m9v 4 5 0x9dddd else 0) else
 (if t=129 then m9v 4 4 0x9b9d else 0)) else
 (if t<160 then
 (if t=130 then m9v 3 3 0x166 else 0) else
 (if t<161 then
 (if t=160 then 35184372088834 else 0) else
 (if t=161 then 1 else 0)))))))
theorem dFs:Has 17 0:=
 m9x (p:=naJ) (by decide+kernel)
end aaa.adI.c2Q.dFm
end
section
namespace aaa.adI.c2Q.dFm
private def naK(t:ℕ):ℤ:=
 (if t<99 then
 (if t<36 then
 (if t<7 then
 (if t<3 then
 (if t<1 then
 (if t=0 then m9v 18 33 0x1fff07fbc1f89079181c5906e781d3607cd01fef07fbc1f2306e78150b0483817a2078901fef07e681c59050300f4405ad01e9b07c041a6c05ad01b5a07eac1f12076b41f0107f341fef0 else 0) else
 (if t<2 then
 (if t=1 then m9v 17 33 0xffff7ff03faa1f200ec3c70a039c41ee00ff0e7ff03f5c1dae0c1304b802ba81d1a0fef07f643bf016dc077804e3c3b201f6a0db40567032181f560f95474703c9a1fb80fef0 else 0) else
 (if t=2 then m9v 15 32 0x7ffcff51f4b3a4c67e8cc61cf73f2c7ffcfea9e0b2cc8276847997473ef07facf1a140c015402c4bd41f74330a2bc86191d583d6e65acd301f433ef0 else 0))) else
 (if t<5 then
 (if t<4 then
 (if t=3 then m9v 15 31 0xfff5fe63eae77e0e7d5e123f4a8000ffe9fb53b485fbca0d99bd3ef07ffafdc1cdda710378ac881fe93c565ad096b1d583f3572d0dc61f913ef0 else 0) else
 (if t=4 then m9v 14 30 0x7ff1fc87b91d8876f1f6880020007fd1f2c6cf15385e51ef08001ff47b517f035a14f07ff1f4465410386ac1fd48a8641a5af9b6f else 0)) else
 (if t<6 then
 (if t=5 then m9v 13 29 0xffb7e43cb1da0f868004002000fec77e2fe15b8ef08004001fc4e205112f82000fec7241e11878ffb9465621958f98 else 0) else
 (if t=6 then m9v 11 28 0x7f4f31c2bba801002004007c4b98d5353801002003c47e5226004007880d52bc00707377c2f0e else 0)))) else
 (if t<32 then
 (if t<9 then
 (if t<8 then
 (if t=7 then m9v 11 27 0xfe5f23ec80100200400800f59b63d08010020040092532a00400800c01dac00648c97555ce else 0) else
 (if t=8 then m9v 7 17 0x48810204080920408172e406422032 else 0)) else
 (if t<10 then
 (if t=9 then m9v 8 25 0x7f8080808080808888808080806c50808080a08c8098903048 else 0) else
 (if t=10 then m9v 6 26 0x7de8208208208a18208208a282081a720616dae else 0))) else
 (if t<34 then
 (if t<33 then
 (if t=32 then m9v 16 33 0x7fff7fee7f7a7dec7b4679dc7bbc7ea87fe07fe07e427676661a5be8680c7a0a7fc27ec873da54683c6855e478ce7b5062e8499660fc7d6c79546cfa76827dc07f1a else 0) else
 (if t=33 then m9v 14 32 0x7ffdff07e65eac7689dd07c65fe47ff9fc6780181a43312706e11fc27f59d4f46e00e915e99d77ba15b811889e475b1d6e54a58247a19f1a else 0)) else
 (if t<35 then
 (if t=34 then m9v 13 31 0x3ffdfe4fb479c3bf5edcfe88003ff1f68e1253d2409990fc27febe5187e39a050ab81fa4d161e30521ad8f355482719e44f1a else 0) else
 (if t=35 then m9v 13 30 0x1ffeff47e5be61f56fec8004001ff4faa7303359bacfc28003fdde98bfb40c2fa5ff8f6a5cb1ca1ad8fd4842c3a96c4da9 else 0))))) else
 (if t<67 then
 (if t<40 then
 (if t<38 then
 (if t<37 then
 (if t=36 then m9v 12 29 0x7ff7f67de7d47f08008008007f87a86d26ae7c28008007ee71052d6108007f06dc3dc6537fb9d2b23475699 else 0) else
 (if t=37 then m9v 10 28 0x7fdf87b9f680200802007d9ae589d580200801e26d9e480200760975960097efb7de5b else 0)) else
 (if t<39 then
 (if t=38 then m9v 9 27 0x3fdf8fd804020100803d1b2f380402010093cd60100802f5e700642ff5d76 else 0) else
 (if t=39 then m9v 6 17 0x2182082081982082eba0644819 else 0))) else
 (if t<65 then
 (if t<64 then
 (if t=40 then m9v 6 18 0x86182082069382082b960aa904b else 0) else
 (if t=64 then m9v 14 24 0x7ff9fe27d39df07351da67d59ff87f59e3663a13b25d29e467ba18663f5154c7bc1d6e5df1aec7a19f44 else 0)) else
 (if t<66 then
 (if t=65 then m9v 12 23 0x7fe7e67806da6ca7867f87fd7b86213142f16907d25d60d00dc6f07353b83f9722744 else 0) else
 (if t=66 then m9v 12 22 0x7fe7ea7aa7747ae7f88007fa7a66665646da7fc7905643b26f07d477c7865f66e6 else 0)))) else
 (if t<71 then
 (if t<69 then
 (if t<68 then
 (if t=67 then m9v 11 21 0x3fe7dcf31e73f8801001fbba05fad72003f46a4849a83fb9b955cfd31a else 0) else
 (if t=68 then m9v 9 20 0x7f3c9d0fa8040200f46a3860100741fd9700aee6cded0 else 0)) else
 (if t<70 then
 (if t=69 then m9v 6 19 0x1e69e8208209a8820816860610eb2 else 0) else
 (if t=70 then m9v 5 11 0x3e10856b0586b0 else 0))) else
 (if t<97 then
 (if t<96 then
 (if t=71 then m9v 4 12 0x76888a98aa24 else 0) else
 (if t=96 then m9v 11 16 0x7faf71b0ac8602f11e929610c511d53351c06c59136e else 0)) else
 (if t<98 then
 (if t=97 then m9v 10 15 0x1fd7899a5f1d07f1b62e8586a9d44b13a4b980 else 0) else
 (if t=98 then m9v 9 14 0x1fae86538a00f8550f98afb9d56862a1 else 0)))))) else
 (if t<517 then
 (if t<160 then
 (if t<129 then
 (if t<101 then
 (if t<100 then
 (if t=99 then m9v 8 13 0x7d7477808074536f80adc13161 else 0) else
 (if t=100 then m9v 3 6 0x2c836 else 0)) else
 (if t<128 then
 (if t=101 then m9v 4 7 0x99851da else 0) else
 (if t=128 then m9v 9 10 0x1f8dc4c271e0d4269d934bf else 0))) else
 (if t<131 then
 (if t<130 then
 (if t=129 then m9v 7 9 0x3c4841a3b68e8424 else 0) else
 (if t=130 then m9v 6 8 0x714720b3031a else 0)) else
 (if t<132 then
 (if t=131 then m9v 3 3 0xf6 else 0) else
 (if t=132 then m9v 3 4 0x6b5 else 0)))) else
 (if t<513 then
 (if t<162 then
 (if t<161 then
 (if t=160 then m9v 6 5 0x1b311457 else 0) else
 (if t=161 then 1 else 0)) else
 (if t<512 then
 (if t=162 then 35184372088833 else 0) else
 (if t=512 then m9v 14 33 0x1fff7fb9f7a77b1b466771bbc7aa1fe07fb5ef8697d0c42b59200721dfdc7df9af638004383b19d127a0d6d03ba56507ccde4e6cc9d9e7e1dfd0 else 0))) else
 (if t<515 then
 (if t<514 then
 (if t=513 then m9v 13 32 0x7ffbfc1f32eac6d13741e32fe47ffbf81dbab743992081acafdc7f83bbd48036529c35fdf56cd43b6a481e66f5c6a4b821f62fd0 else 0) else
 (if t=514 then m9v 12 31 0x7ff7f27b47386fd76e7e88007fe7d76ec4db3fa6237dc7ff7d868b3121cf5ec7f37224453747337cf6a86727d27d0 else 0)) else
 (if t<516 then
 (if t=515 then m9v 11 30 0x1ffbf4796e61d5bec801001febd26328d160bdc800ff5df2731b8965ffbd656253199bf682304978b72 else 0) else
 (if t=516 then m9v 10 29 0x1ff7d9de751f080200801fc745584fddc802007e9a839530801fc6b8a6599ffa1af545dae else 0))))) else
 (if t<576 then
 (if t<546 then
 (if t<544 then
 (if t<518 then
 (if t=517 then m9v 9 28 0x7fbe1dcf68040201007db514ce68040200f67a41601007b1c977007ece2c55f else 0) else
 (if t=518 then m9v 8 27 0x7f7c7d80808080807a6b7880808080959e8080805c71806268e0c2 else 0)) else
 (if t<545 then
 (if t=544 then m9v 12 24 0x7ff7f17a76f866a6d37ab7fc7f075255035a4b875a7ab5b43234cc7af75c5e46c07b17d9 else 0) else
 (if t=545 then m9v 11 23 0xffdf9bc06dad95e1bfc7fef99a7a2a436dd9f9b5e3be781d7bcf5e8c0de93d9 else 0))) else
 (if t<548 then
 (if t<547 then
 (if t=546 then m9v 10 22 0x7fdf5755ba75dfc801fe7816a421927fde14fcbb6bdf6769d261dbc else 0) else
 (if t=547 then m9v 9 21 0xff7bb99cefc80401fade50b0a00fd681ad8effa159ce0c0 else 0)) else
 (if t<549 then
 (if t=548 then m9v 7 20 0x7ee5a3d810203c64da04074616c0afb1139 else 0) else
 (if t=549 then m9v 5 19 0x3daf842109d21082dd0637b9 else 0)))) else
 (if t<608 then
 (if t<578 then
 (if t<577 then
 (if t=576 then m9v 9 16 0x7fbd1969855bb1e69a030f1d0cf201cda4e2 else 0) else
 (if t=577 then m9v 8 15 0x7f765e54707f6c260a68764c4c4f61 else 0)) else
 (if t<579 then
 (if t=578 then m9v 7 14 0x1fb85cda03e52297bfa5684a6 else 0) else
 (if t=579 then m9v 6 13 0x1f71d8207546e0b322d7 else 0))) else
 (if t<610 then
 (if t<609 then
 (if t=608 then m9v 7 10 0x1fb74c9de362e814b1 else 0) else
 (if t=609 then m9v 5 9 0xf491af73c69 else 0)) else
 (if t<640 then
 (if t=610 then m9v 4 8 0x7578bc36 else 0) else
 (if t=640 then m9v 3 5 0x304a else 0)))))))
theorem dFt:Has 17 1:=
 m9x (p:=naK) (by decide+kernel)
end aaa.adI.c2Q.dFm
end
section
namespace aaa.adI.c2Q.dFm
private def naL(t:ℕ):ℤ:=
 (if t<133 then
 (if t<42 then
 (if t<11 then
 (if t<5 then
 (if t<2 then
 (if t<1 then
 (if t=0 then m9v 20 33 0x80078807f8837c88cf309b648a0df094eb085fa0807f8807f886798a0df0d22d8e8970bec108df20807f882fd09b648d9a60fd820c5ba08a75887788a9d60c5ba0a2dd0827d886f90916e887788817e8807f8 else 0) else
 (if t=1 then m9v 20 33 0x8000f8016880d2083ed08a7948fa508c4e0845608072680168818d88a500a0f58b4e90a7c908b130807f880bb888ef8a5f80c4160b0318893a8828c892de0a90409aa90827d8836248b4788672081158807f8 else 0)) else
 (if t<3 then
 (if t=2 then m9v 19 33 0x400018005b009da0818c38d68da1d1b352183ac06548005b012fe1600cbbbcb11dd5f426444ac07f88049309e72724261fdebf5171ffe205e6439038c9cd0e49a13ec4ccabc192f305726091c7d46 else 0) else
 (if t<4 then
 (if t=3 then m9v 17 32 0x8001c015206af107a95394de7a408705828001c029612c73924cf7d70b4ea87f07f88028c23126c919186d101cc24205712529a9dd47c7a445130c8d576cea561e7b2b29 else 0) else
 (if t=4 then m9v 17 31 0x4001a00fd03d886f645f5a2245037880004003202dd0dfe99bc52dfa480d053a800340589fa18eb0c77633f38a00e533fec9c054cc2294caf403932b37051476d95a else 0)))) else
 (if t<8 then
 (if t<6 then
 (if t=5 then m9v 17 30 0x2001500a581b641d8a0c3d0150800040002003d027685dc44e4a129d01e6800040079ef80dd2c6cb93cfba001522c2b48050e220e7cb57e34a1b33894312d6c9 else 0) else
 (if t<7 then
 (if t=6 then m9v 15 29 0x400f80ef04c2082402480010002000403c82e70b0207e3ff880010001ef437556cf8f09200047bdafe34341ffc2f0d3c04d90158e36b1 else 0) else
 (if t=7 then m9v 14 28 0x80060058001fec800200080020007fedff67f61f88800200083ae4ab9b461cc8001b7d434d54c7a12c2bf05aae6b6ca7a8 else 0))) else
 (if t<9 then
 (if t=8 then m9v 14 28 0x802202880e2008800200080020007f61f787e81fc0800200082b23c496921cc8001cd452f17987d927fcc9da66aa2aa4d0 else 0) else
 (if t<10 then
 (if t=9 then m9v 10 28 0x822288e20f802008020076178681f8802008127cbc2448021c791e88314a2a9403b966 else 0) else
 (if t=10 then m9v 11 28 0x80301603401801002004007f6fda01406801001f7baa6deefe00462abd4aa09afd35ccc97035f else 0))))) else
 (if t<36 then
 (if t<33 then
 (if t<32 then
 (if t=11 then m9v 10 28 0x7fdfa7d9fc802008020082e2c8aa0280200811f2721e9801d4659be7f6a6d9a9ab2a7a else 0) else
 (if t=32 then m9v 19 33 0x4000f8021b01f2e0f69445d38b4b50fa0a09ce401d1802d104e0e352cd1f67b1d5941d4a209bc02a3817711d13ecfc66817cb1bb510eb614644fc1cbab4342a6a0b09436249339f131de08ac406e7 else 0)) else
 (if t<34 then
 (if t=33 then m9v 18 33 0x2000180082016581ea6171189ab2222e8367e019b800b603ae8700a655badfaa9d178c8d202a3809262025a70033fecc15163aa782f324ceba7b5e63188584a52beb79c6565d91cda2a18 else 0) else
 (if t<35 then
 (if t=34 then m9v 17 32 0x8001400b603070679875c444ea120301658001c01fa0bc51e7ba57154d3e430902a38028c1c5e58757002b7dec78860571125f9246c3f2220c53463c8decc802549d21b7 else 0) else
 (if t=35 then m9v 15 31 0x1000e01b4173897f1e1a28e40ff80010026070c759b181898a805c1f5800d047622b485894e90e3603950c4daf75dda48834936f68f0114063cc4 else 0)))) else
 (if t<39 then
 (if t<37 then
 (if t=36 then m9v 15 30 0x2002403b824f09a20fd40708001000200941448b8925b225340d280010061ea1b3e3651cef6a0054cdfcd2d600217026f11e1ebdb8fb3b28d else 0) else
 (if t<38 then
 (if t=37 then m9v 13 29 0x100581441a20bf014800400200101e85ac53a1210148004001e16bfb5b738d600136cd49dd01f948850822ed0ddebdc else 0) else
 (if t=38 then m9v 13 26 0x1ffeffd80040020010008004005fecfe380040020a519b9274226000e68551b0cde9f442ce74f7e9d72aa else 0))) else
 (if t<40 then
 (if t=39 then m9v 12 28 0x8018058078018008008008007fb7ef7f47f180080084395c9f38988006b73924b57bfb4ff7fa9dbb7a06 else 0) else
 (if t<41 then
 (if t=40 then m9v 7 28 0x83163c2810204076bda3f8102261e73203210862d5d6f6a47 else 0) else
 (if t=41 then m9v 9 19 0x406050180401f6e2663aa011ebb5ae10b62731568d4 else 0)))))) else
 (if t<97 then
 (if t<68 then
 (if t<65 then
 (if t<64 then
 (if t=42 then m9v 7 20 0x8312240810203c6cf203c70f20d4d952c50 else 0) else
 (if t=64 then m9v 17 33 0x100018009c025a04f7060e8441419d2047f003c8016c0a761ebb2d24a25f4c9ce1c3300a88124c62bac1c9a65cba45c5b6a1799495dc5d9542da160125e7b450cac3234bf0c8a else 0)) else
 (if t<66 then
 (if t=65 then m9v 16 32 0x80018011807581a083268333817980348003805783278d5c9bea9b3989db80a88051856a9d88c260bae38e4682b8915fa32e940a87e49caace039b1c98c58ebb else 0) else
 (if t<67 then
 (if t=66 then m9v 14 31 0x2001803e05883f21658376028800200681d6327a582bf79536089801a0d89512d47b6923c681ca521b1065ac8f02614d26660e8bae3f3 else 0) else
 (if t=67 then m9v 13 30 0x200300d81e41de0bf01580040020130879204e3638b0438004049f3cdb96b6bcd201538fd3ad8521e8ac737db30516ed47 else 0)))) else
 (if t<71 then
 (if t<69 then
 (if t=68 then m9v 12 29 0x80180881581480580080080080c84888484280c8008007aa69165375f800925b8ba5a7cf58c3246a35226a0 else 0) else
 (if t<70 then
 (if t=69 then m9v 11 18 0x1ff3fc8010020ac6992b0760039753ac11ddd15cfd426aa4ac else 0) else
 (if t=70 then m9v 11 17 0x3fe80100209c5f90b09e003a157ac41f6cf7c4d2f68f498 else 0))) else
 (if t<72 then
 (if t=71 then m9v 6 14 0x8659a181b4dc8ebc1fc26 else 0) else
 (if t<96 then
 (if t=72 then m9v 7 14 0x1fba6cf2048c17a12a14b5532 else 0) else
 (if t=96 then m9v 15 24 0x800700c209943d88cf115320d5401880a30ef67ffdde5ad97137615c50c2bfd748721c34d10c823347652a4441 else 0))))) else
 (if t<103 then
 (if t<100 then
 (if t<98 then
 (if t=97 then m9v 13 23 0x400e0550e191749c21f9015803424e70f870be747ca0e52f6b0d4ce2319538f49517692123d else 0) else
 (if t<99 then
 (if t=98 then m9v 10 22 0x80e24a2acc98e0c8020c90a8da1e2182aabf16da92227ca61b795f7 else 0) else
 (if t=99 then m9v 9 21 0x10389486250380401dcb251b7e0139d8db1ca8b1130516b7 else 0))) else
 (if t<101 then
 (if t=100 then m9v 8 14 0x838f958380714d5c6ba7daadbc98 else 0) else
 (if t<102 then
 (if t=101 then m9v 8 14 0x838f958680714d5a7da7d49bb098 else 0) else
 (if t=102 then m9v 4 8 0x9a960276 else 0)))) else
 (if t<130 then
 (if t<128 then
 (if t=103 then m9v 5 9 0x11a520c3318d else 0) else
 (if t<129 then
 (if t=128 then m9v 12 16 0x80684e968acaa3a87e872ab4d16ad089aa58e87a0da0186c else 0) else
 (if t=129 then m9v 10 15 0x2068c27e9e21e82a3c9da3886a7ad4640a1e0f else 0))) else
 (if t<131 then
 (if t=130 then m9v 5 7 0x3110a2bc7 else 0) else
 (if t<132 then
 (if t=131 then m9v 4 6 0x488be8 else 0) else
 (if t=132 then m9v 2 4 0x5e else 0))))))) else
 (if t<577 then
 (if t<518 then
 (if t<512 then
 (if t<161 then
 (if t<160 then
 (if t=133 then m9v 3 5 0x329b else 0) else
 (if t=160 then m9v 8 10 0x8abceebc8aa8f399a871 else 0)) else
 (if t<162 then
 (if t=161 then m9v 4 3 0x3d3 else 0) else
 (if t<192 then
 (if t=162 then 35184372088832 else 0) else
 (if t=192 then (-1) else 0)))) else
 (if t<515 then
 (if t<513 then
 (if t=512 then m9v 18 33 0x2000f8043607cb87b4a45d39696a3e8284e7201d18046a0f3f94b8edf6bcd462cb9a8c926020781dd249a7c17f3929cbe23a2a158565a84acbd6be8aa282da21848911fe21cf81aba02a3 else 0) else
 (if t<514 then
 (if t=513 then m9v 17 33 0x100018010405960f5317119356488ba1b3f019b8010c0b122a9d4d97c6a15e3564d41020780afc4e9ec091c65ad11fc91a60c052945ac88ce91216d1277ab57bcaed643791512 else 0) else
 (if t=514 then m9v 16 32 0x8002802d818386798eb8913a890181658002805a845696dfb8d9bfcf99e48207802d84239acac69ec94d9485815088c3910d86ec89d89ef3d6359e8c98cf9533 else 0))) else
 (if t<516 then
 (if t=515 then m9v 15 31 0x1000e01b4173897f1e1a28e40ff8001001a04fc55ea4e5683a62fc190800702720d742a98aa309fa019cbedc149456a337b3ad6012e8b9528bb8d else 0) else
 (if t<517 then
 (if t=516 then m9v 15 30 0x2002403b824f09a20fd40708001000200640e488491ba21c0c0ae80010031edab6556b5cf4b200249d5ba87495a149aba92edec8592d934fb else 0) else
 (if t=517 then m9v 13 29 0x100581441a20bf014800400200101483cc3960d50178004001e7cccd62f3b2e0012d6c5cd7ce09c98314b2ec501ec54 else 0))))) else
 (if t<546 then
 (if t<520 then
 (if t<519 then
 (if t=518 then m9v 12 26 0x7ff7fd8008008008008008017fc7ef8008008228ab8f88418007585cd6737c49c6c1699ba0291e else 0) else
 (if t=519 then m9v 11 28 0x80301603c01801002004007f6fbdfa3f78010020cc8a99b112003894b8b09f4d2dd6d3caa44b6 else 0)) else
 (if t<544 then
 (if t=520 then m9v 8 28 0x81858782808080807b6f737f80807e838f868090a59782490f513959 else 0) else
 (if t<545 then
 (if t=544 then m9v 16 33 0x800180138096827b860e88828674823f803c802181ea8b3da0fab226a4c08a41807a815f8ec4b9cce2eec5158d808602a5b7c880aa76857e91d7b14f95048c198657 else 0) else
 (if t=545 then m9v 15 32 0x8003004603ac1a0864d0cce0bcc034800500f6120499ea8634f06396407a805b0c6e8a06761c6fb22fe0a8489fa4172b0222e4f2dd2f13bda689c872 else 0)))) else
 (if t<549 then
 (if t<547 then
 (if t=546 then m9v 13 31 0x400601f05887e45961bb02880040120a323ab5a628e7bb065801c1d65b1766c09c99e0672e8b9d4e1e4bf2a4d0a4cd210122b else 0) else
 (if t<548 then
 (if t=547 then m9v 12 30 0x80180d83c87785f81580080080685d993a8594783380080979860a5f1779804a81f5dc6a8d03cc0465572375e0 else 0) else
 (if t=548 then m9v 11 29 0x4018110560a405801002004088611661740a801001e0af3592e6e004ddd4f71a06a1602cb20d62ef else 0))) else
 (if t<550 then
 (if t=549 then m9v 9 18 0x1fefe8040211289cc3200d83ca81d56afa592fb42 else 0) else
 (if t<576 then
 (if t=550 then m9v 9 17 0xff804020f2398c3e00dd44a99f35be6d22cf38 else 0) else
 (if t=576 then m9v 14 24 0x800a02083322909142388847201080b6213a37f097b2b62b7854282abef6918871665ac65e6a19416253 else 0)))))) else
 (if t<1024 then
 (if t<608 then
 (if t<579 then
 (if t<578 then
 (if t=577 then m9v 12 23 0x80281c8969749a08a880e80384e9e7c9dc5791b833963afb9aa8dba9ef63a5fa3d94c else 0) else
 (if t=578 then m9v 10 22 0x80a189728890a0880206872358de1181261c32908d5f193e076e9fb else 0)) else
 (if t<580 then
 (if t=579 then m9v 9 21 0x1028645a190280401e8cc61bb60126bad2dfab131b4948d4 else 0) else
 (if t<581 then
 (if t=580 then m9v 6 14 0x8659e181b3d46adfafca8 else 0) else
 (if t=581 then m9v 6 14 0x8659e281b3d37edf6abe8 else 0)))) else
 (if t<611 then
 (if t<609 then
 (if t=608 then m9v 11 16 0x80709e5a565a3b0fe19d37c9f53624d14e0d40e77442 else 0) else
 (if t<610 then
 (if t=609 then m9v 9 15 0x40e313f9e43e091898c6a1d38cdc9a770f else 0) else
 (if t=610 then m9v 3 7 0xd4afa else 0))) else
 (if t<640 then
 (if t=611 then m9v 2 6 0x6be else 0) else
 (if t<641 then
 (if t=640 then m9v 7 10 0x2258d962250df3683d else 0) else
 (if t=641 then m9v 2 3 0x1d else 0))))) else
 (if t<1057 then
 (if t<1027 then
 (if t<1025 then
 (if t=1024 then m9v 15 33 0x40018027025a13dc60e910519d211fc03c802b04de38ed4d0bf1d5c36334c04c81451b26d386d09be951856113cdabb5273f420f5c5839e851ae21d04213 else 0) else
 (if t<1026 then
 (if t=1025 then m9v 14 32 0x800601181d61a08c9a33385e6034800602385665e0b1e2c4991f604c804a1539e6f1d5c1f242b81be3099ad644686d658ebd325cd92e2364 else 0) else
 (if t=1026 then m9v 12 31 0x80180f8588fc9658dd82880080282d94dc08d4fa6d84180182d917b14bcf94780f951b5c9aa92b88ab2e91775c8c6 else 0))) else
 (if t<1028 then
 (if t=1027 then m9v 12 30 0x80180d83c87785f8158008008038338e697d8c98238008037a96926987b580198dc86ac08895032386023fe674 else 0) else
 (if t<1056 then
 (if t=1028 then m9v 11 29 0x4018110560a405801002004048310ba0d408801001ecb5a684f3200490b6d48a0f2b1284c4132341 else 0) else
 (if t=1056 then m9v 12 24 0x801810866948a289c488e8088128d4b8aea0d1491886fabcd5cb2c89da1add4a4a9a58e0 else 0)))) else
 (if t<1088 then
 (if t<1058 then
 (if t=1057 then m9v 11 23 0x10060744b9753422a4078030765d5cdb7b1d607c72a0b2722bcead3f39a60c86 else 0) else
 (if t<1059 then
 (if t=1058 then m9v 8 22 0x818caec4a184808286868a8681aaf8c69b66727a487a else 0) else
 (if t=1059 then m9v 8 21 0x81868b868180807a6662788093baa684582e664e6b else 0))) else
 (if t<1089 then
 (if t=1088 then m9v 9 16 0x80c367977afc561f5cd8d9a2f54f6d529319 else 0) else
 (if t<1120 then
 (if t=1089 then m9v 7 15 0x106455a9160c69b222d1df3a8c7 else 0) else
 (if t=1120 then m9v 5 10 0x236dda34e5290 else 0))))))))
theorem dFu:Has 17 2:=
 m9x (p:=naL) (by decide+kernel)
end aaa.adI.c2Q.dFm
end
section
namespace aaa.adI.c2Q.dFm
private def naM(t:ℕ):ℤ:=
 (if t<193 then
 (if t<66 then
 (if t<32 then
 (if t<7 then
 (if t<3 then
 (if t<1 then
 (if t=0 then m9v 22 33 0x1ffdd07f6b41efbb070e481802b059a6819e620790701fdad07f6b41e1c9059a6808081005fa80db2606fbb01fdad07c83818cf382a95c04fb20483801cf3106cd34091ef80154814f5c07d18418bca0367f21827e073cc41e09f8 else 0) else
 (if t<2 then
 (if t=1 then m9v 21 33 0xfff977fba03ed221d5580c99ec59090315641d8a00fde5e7fba03dc74197d206fa001cbe0203681be1a0fdad0825bc465b824f9210df207c9dc3d5582320a173410cc4a04c828201ea134544b78203e692243440f4ed0 else 0) else
 (if t=2 then m9v 22 33 0x1ffff27ff971fed687e5c8dec0e677c811e47387d7e85fec967ff971fdc747c79a9d8442729cbddf2977d8a01feacf81adda2ac2497b16658980894e32045518bf2aedce51c9a9e65fce480f61a5b8abb57f662c4c08cc1d60396c else 0))) else
 (if t<5 then
 (if t<4 then
 (if t=3 then m9v 21 33 0xfffff7ffe43ff159fcb64fa29f7ab193da7f9f929cff9627ffe43fe391fa768f90ee7c5a2bf7049fe9e8ff96281d3445db8a696e5327848bb66c166523aa8d86f02d976b4e6ba205c7b37c5dc26a9487f423ca530524e else 0) else
 (if t=4 then m9v 19 32 0x7fff8ffdf1fda3bed387b884f8621fbc8bffe27fff8ffbf1fc973eddc7db5f012fe06284012781b3d1659266a3cc97e8d9ed09dd631dedc759ca11f3108209b04b92fb5c6318ff23286c0ca2 else 0)) else
 (if t<6 then
 (if t=5 then m9v 18 31 0x1fff67fe01fdae7ed59fcdc804e2013480001ffec7f6d1f1ea77ef5e83c8135203107e9f9de9a6e8e9c70c7cb8dfee66db08a9140a5296e2480295749024d61733e6e615de72 else 0) else
 (if t=6 then m9v 18 30 0x7ff41fe807eefdfb507fbe200708000200007fdc1fb117c52df1a88085202147e589d341658cd99d175831f2c46ee0cb9470e3ed6a1e7e64985cf2f40d830a710ede354 else 0)))) else
 (if t<10 then
 (if t<8 then
 (if t=7 then m9v 16 30 0x7fc87e407af879f57d7c7fc88000800080ee856a8a0986f2838080a87d9f6b7e441039665e6577e8731f37de0b9950427a7a71f24eac65c77c5d7a42 else 0) else
 (if t<9 then
 (if t=8 then m9v 15 30 0x1ff23f207af8f3c1f4a3fc8800100020704594981127d21503fe48070f89197029786780fd625786bdce0951fb9efd5a16f71d478a7704436 else 0) else
 (if t=9 then m9v 14 25 0x20078002000800200080020007f21fc881c2380a842c4098f223088c2b60c3d24ec815233aa2922bc83ba01c else 0))) else
 (if t<12 then
 (if t<11 then
 (if t=10 then m9v 15 30 0x2003c03881430312030c01c80010001fcf3d757468eb8df4a3feb8001083656351e993e9055dcb8255e43cae41e057b0e137c2cbd5b923c4f else 0) else
 (if t=11 then m9v 13 30 0x200501081740de0350078004001fbcf1c6fc38f1f290027f6c0a24754669364031a5a4240ffb2ba0629bf0712a8590ae98 else 0)) else
 (if t<13 then
 (if t=12 then m9v 12 30 0x7ff7f87e87e07ed7fa80080081287e93592f8608038067c46354825d27c797fe67fd6a47801b04f8cb1d9bb8eb else 0) else
 (if t=13 then m9v 10 29 0x1ff7e9f47e200802008020686e24832008020684a0c7f5fa7596056206865702d99e6e9f4 else 0))))) else
 (if t<39 then
 (if t<35 then
 (if t<33 then
 (if t=32 then m9v 21 33 0xfff977fc563f2771e5570e1f296cb273966d1efbb0ff3b27fba03e1c91afd08984823c3c0ab35d1d8c30ff0247f5bf3c86c99b9d4b74cc6b742bd2ad9f0b8cdb83666fb03bd8e1fccdef802b7430e3a6961fff2ef7dbc else 0) else
 (if t<34 then
 (if t=33 then m9v 20 33 0x7fff27feaa7f3187bfa974daa6edb0725087b2cf7f7267fe5c7e224749125fbb25383763b1b784a07f4c382b7a912a4a52f9a14628cb1c803339082bcd6b3e95e1a443c81b669f60fc89a58b2649225d7f19e else 0) else
 (if t=34 then m9v 20 33 0x7ffff7ffd47fd8e7f00e7ca897a1c27ad547e1127fc207ffc87fa1c7d97e794e47763f7b38c7e8767fb8481f4a8cd2c9d9dc9d5028d80f829be8e138c16e6d80909d89481a6f9a503be86a8ef6e8e67181c12 else 0))) else
 (if t<37 then
 (if t<36 then
 (if t=35 then m9v 18 32 0x7fff5ffac7f485f4bc7a955ec687e44dff467fff1ff2c7ea59f2567cacdffcd80aa1ffad825ca3dbca36de8c22924ca171391ff74a7ded17e92f4830d285cfcf1325100922c60b82 else 0) else
 (if t=36 then m9v 17 31 0x3ffe9ff70fec07ec13f819ffc9004080003ffc1fe0cfb087aedbe73a04c900fc7f38bd6f1cf2ee84e7dab40871d90aa24e3d83b5df20304db514eb6366eddbb6f6c2 else 0)) else
 (if t<38 then
 (if t=37 then m9v 17 30 0x1ffecffb07f8fbfc51ffcf0028800040001ff3cfd1b7c38be522011100c47e823aebd9dfacec075d93eb75c5ee75971fb6b04d1fb04cbbd3bdd33ab9cbdaf502 else 0) else
 (if t=38 then m9v 15 30 0x1ff93f907d7cf9f9fb13ff580010002012c0bd8207019605fc03f7da8db7d38a23e765e6f315bd895b7029ca409eec336938dcc7f9d30bceb else 0)))) else
 (if t<42 then
 (if t<40 then
 (if t=39 then m9v 13 30 0x1ff2fc87afbcf1f4aff2800400207116598149f6150ff98073e25970a5e6783fae579af7e1247a9eb1674f7053ea70111f else 0) else
 (if t<41 then
 (if t=40 then m9v 12 25 0x8018008008008008008007f27f2831988c67d5cab58e08f5cfaf85a76831942b8e97384d82a else 0) else
 (if t=41 then m9v 13 30 0x200300880bc07201d0048004001fd8f797633b95f68ffd80342965f14c094f4179d30a624efbb46076c933ed3475bf4f31 else 0))) else
 (if t<64 then
 (if t<43 then
 (if t=42 then m9v 11 22 0x1febeb79cf4dfbc017f8fd609443840fc5d1a77474efa08b203d0d69c6bdf else 0) else
 (if t=43 then m9v 10 22 0x80a0f89e2883200801ef67546629f48ff14d827b81e72cbe9990e32 else 0)) else
 (if t<65 then
 (if t=64 then m9v 18 33 0x1fff27fbe1f7ec77885ae8e64191aec07958dfd3e7f971e7d45e9b89d2e0a274dbad6df41fb5d8193a1bd88465dd3ea74781e77988616a375bb93e6064810fa4da1acef5f7508ec6dea4e else 0) else
 (if t=65 then m9v 19 33 0x3ffff7ffc0ffa3dfbeb3e71b7ad9cf74cdf9953fe707ff90fed51f0ee3a95a71156ed539f5763fda681a651603a67504cf548b9cb03602287857f62c23492f7520626c9367abedd12ba6295bc033a else 0)))))) else
 (if t<101 then
 (if t<73 then
 (if t<69 then
 (if t<67 then
 (if t=66 then m9v 17 32 0x7fff3ff49fd1afa887acebd9b1f89aff867ffe3fd71f720f39778503e2d5fc50ff7d82a348d7aa7e9568295f042cd24971ab0af37e545d20d8142c0cf9c4a22248c504cc else 0) else
 (if t<68 then
 (if t=67 then m9v 13 31 0x3ff5fb8f5f75a3b31f38ffb8003fd1f20e686c03c2218d0327f73ca1964bbc86dc8a1d2878c09e31e2298d6b3642e1de30e96 else 0) else
 (if t=68 then m9v 16 30 0x7fff7ff87fea7fec80058008800080007fdc7efe7d877df3802880377ee478326c496af5773e7e64767151f83f3e6acb7f2d6eee53c7713d77617cdc else 0))) else
 (if t<71 then
 (if t<70 then
 (if t=69 then m9v 14 30 0x7ff9ff07f49fc97fa9fff80020007ff1fda7e1df8280420127e1dc825b315cc6d59ee67184e361a457367d099ef4009ac273d9ee0 else 0) else
 (if t=70 then m9v 11 30 0x1ffbf87d2f91f9bfe801002044338dd16e0c3ff804fbdc433272101a32591b99139eb4dcc2b42a2f439 else 0)) else
 (if t<72 then
 (if t=71 then m9v 11 18 0x1ff3fe821202b85c09c3112285a0d013c20c458a1923a0841a else 0) else
 (if t=72 then m9v 10 22 0x7f9f2779e07e20080a1e9eabb99a0f761675ba048498a3b5ac6f1ed else 0)))) else
 (if t<97 then
 (if t<74 then
 (if t=73 then m9v 6 16 0x7d820035a754672952125726 else 0) else
 (if t<96 then
 (if t=74 then m9v 7 15 0xfdd34710235bc93204cc34a345 else 0) else
 (if t=96 then m9v 16 33 0x7fff7fec7f597d147881751477967d187fad7fc87c8c6c294a0f377352c774797f2382d691fda6a6a1f38cea80158edcc980ec56ac26831c9c44c71e8c7192fe7e26 else 0))) else
 (if t<99 then
 (if t<98 then
 (if t=97 then m9v 16 32 0x7fff7fee7f827e4c7cee7d3c7eec7fdc7ffc7f8c7cd0767c72b677ba7da47fb682288efaa4eaa772935c83e78c72bba8d3dca01682dc95a0b4b58ce08c3480b4 else 0) else
 (if t=98 then m9v 12 31 0x7ff7f47ca78e78e7d07f98007f87be7346ef7827fa7fe839968b09b06a7f938971e46fc1b6a8c0a8cd969649887f6 else 0)) else
 (if t<100 then
 (if t=99 then m9v 13 22 0x1ff4fd67cebed60190097d936e93be90468c3ea5bc257a05b2b6df96c5a34134ddc4ef72 else 0) else
 (if t=100 then m9v 12 22 0x7fd7eb7cd7d37fd8037dc6f55364d368c7b570131d10a5a27ca64a3a46dc7177c7 else 0))))) else
 (if t<131 then
 (if t<104 then
 (if t<102 then
 (if t=101 then m9v 7 11 0x10e0409941d3469c174c else 0) else
 (if t<103 then
 (if t=102 then m9v 8 16 0x8398c5d4aa8c8fcefdbc8989a4a1808a else 0) else
 (if t=103 then m9v 5 9 0x11b728a249d3 else 0))) else
 (if t<129 then
 (if t<128 then
 (if t=104 then m9v 5 10 0x235c5212b5231 else 0) else
 (if t=128 then m9v 13 24 0x7fe3ef1cd0b8c4f430a1e00fec8304a6aca969c98c41e23798f6ef4d83e0f3337c91c9b6528ff7 else 0)) else
 (if t<130 then
 (if t=129 then m9v 11 23 0xff1ee388698e21ee3fc83d36314670ac5182486bcfd56ca1d4eccbd28a51bf2 else 0) else
 (if t=130 then m9v 10 16 0x7d1a03b0b65f1fa710c203d497dda5435c7759f1 else 0)))) else
 (if t<161 then
 (if t<133 then
 (if t<132 then
 (if t=131 then m9v 9 16 0x7d340ec58593d1c4640b2b1ecd0443d1cb00 else 0) else
 (if t=132 then m9v 5 8 0xaee2b4f595 else 0)) else
 (if t<160 then
 (if t=133 then m9v 4 8 0xaea52a7a else 0) else
 (if t=160 then m9v 9 9 0x10a8a389d91ec147a8300 else 0))) else
 (if t<163 then
 (if t<162 then
 (if t=161 then m9v 5 8 0x58575faf4b else 0) else
 (if t=162 then 35184372088832 else 0)) else
 (if t<192 then
 (if t=163 then m9v 3 8 0xbeb565 else 0) else
 (if t=192 then m9v 5 8 0x58575faf4f else 0))))))) else
 (if t<609 then
 (if t<547 then
 (if t<518 then
 (if t<514 then
 (if t<512 then
 (if t=193 then m9v 2 3 0x1e else 0) else
 (if t<513 then
 (if t=512 then m9v 20 33 0x7ff977f8ac7c9dc72ab861f295964e659b477dd87f3b27f85e796c85d1b2259ca0988136f8c6ebc67f2607eb7e72a3a50bd63c1945992d75bc678a0a5be9c4c7ea6d4187e44d77a7b66df06ab687ee8778caa else 0) else
 (if t=513 then m9v 20 33 0x7fff27feaa7f3187bfa974daa6edb0725087b2cf7f7267fe9e7e69c763e26456e5996967415792087f5e1824c68e3b89ddab991ac888147f9258ea01c3c87da7eb9d8fc811589c3c9c092b89794904337f4f8 else 0))) else
 (if t<516 then
 (if t<515 then
 (if t=514 then m9v 20 33 0x7ffff7ffd47fd8e7f00e7ca897a1c27ad547e1127fc207ffd37fb247e0747a8ea790287c0b27ea9c7fbc681b2a8af8698d8c97d188a68f81da08cc98bb152ceb0899718812719842fb966e8d9c68d48681b8e else 0) else
 (if t=515 then m9v 18 32 0x7fff5ffac7f485f4bc7a955ec687e44dff467fff5ff587efd9f6ad7e1aa01c780731ff818230a38cba04da7cd68f0e211679183b41b9ea08288e6822e68422ce65e50d491e220c7f else 0)) else
 (if t<517 then
 (if t=516 then m9v 16 31 0x7ffa7fb87ec07d827e067fe4804080007ff47f4e7c7678a97b6c81bf80bc7f6f7cce79d97be481b281f275314ca2376669e881456b3346f4673175cc79a4 else 0) else
 (if t=517 then m9v 17 30 0x1ffecffb07f8fbfc51ffcf0028800040001ff82fe107d5d3ec8e00e9009d7f093cca9c42ee36f7a393f211d7649fb83d61b524dfce0db3a4fe136e6ddb84f7b6 else 0)))) else
 (if t<521 then
 (if t<519 then
 (if t=518 then m9v 15 30 0x1ff93f907d7cf9f9fb13ff58001000201a41268405051a06740367e98e8d97d12d386e56f6e1dc0280e35fcc671f4aba115b14dcb1eeebe0e else 0) else
 (if t<520 then
 (if t=519 then m9v 13 30 0x1ff2fc87afbcf1f4aff2800400207116598149f6150fff8073e25970a5e6783f06579af7e0b4851f13682f7051ba77f111 else 0) else
 (if t=520 then m9v 11 25 0x40180100200400801001fbbf8827262dae14a231722fdeedc137a09488ae51e614408 else 0))) else
 (if t<545 then
 (if t<544 then
 (if t=521 then m9v 12 30 0x80180881781c80e8048008007f179c71b7347c87fe7fc832954a6395e8256e33612996b08175822005d6693769 else 0) else
 (if t=544 then m9v 18 33 0x1fff27fbe1f7ec77885ae8e64191aec07958dfd3e7fa79eba763e48d4de1c495071e70881fc0d8130a12907fc1dc3ac72891e83f86d568023abd9e3e5c805a24039a328df09c8bcfded03 else 0)) else
 (if t<546 then
 (if t=545 then m9v 18 33 0x1ffff7ff81fe8f7df59e71b75b39dd337cca9fe707ff4dfc2f79d45b8dd675b1c1617b6ddfde882c06485fa99a2a14f9106a087991a834b6ff0a5299fe8219282b0cd07a3f91922fe035b else 0) else
 (if t=546 then m9v 17 32 0x7fff3ff49fd1afa887acebd9b1f89aff867ffebfdfdf92cf6b37a613eabdfc90ff7e824b479b68e8d4790910841ffa431d9bc5e85c518ae095b3e16c9dcc94ca434904e8 else 0))))) else
 (if t<577 then
 (if t<550 then
 (if t<548 then
 (if t=547 then m9v 11 31 0xff5ee35f568b31ce3fb800fddda2fe500e1a46c1f87153b4161acdf6927f7a4dc95da7a5e0d30c72a2b6e else 0) else
 (if t<549 then
 (if t=548 then m9v 15 30 0x1fffbff87fd4ffb2002c00880010001ff3bf4b7c7cfa1200e40297ea4ed55a46b4307644fbf5cd721d12bd2c931fc6349644ded6c5d213dc6 else 0) else
 (if t=549 then m9v 13 30 0x1ffcff07e93f25fd4fff8004002002ffd7ee3f3602b00e7dcb7bd5189ff6a03d35bb05570532a79f2cc7833f3211ca4f40 else 0))) else
 (if t<552 then
 (if t<551 then
 (if t=550 then m9v 11 30 0x1ffbf87d2f91f9bfe801002044338dd16e0c400804fbdc4332720fea32591b7d12df4ceac3f2ea3fc2b else 0) else
 (if t=551 then m9v 9 18 0x1feff834c315a8aac6a3d9cf654a1125b64be1307 else 0)) else
 (if t<576 then
 (if t=552 then m9v 9 22 0x1fef977bc1f9008041e4d4293411ce9843b9606c639b31bef2 else 0) else
 (if t=576 then m9v 16 33 0x7fff7fec7f597d147881751477967d187fad7fd37d3a701254a645865b5676907f4a823a8dde9cc8975287527f468c2abafed41e9ffc82039718b7d088218eb57e4c else 0)))) else
 (if t<580 then
 (if t<578 then
 (if t=577 then m9v 16 32 0x7fff7fee7f827e4c7cee7d3c7eec7fdc7ffd7fa67d86789c75a679787e0c7fc081c08c0a9d4c9e8c8e3082978a8cb230c581993b81f2929dacb18a778a3c80b5 else 0) else
 (if t<579 then
 (if t=578 then m9v 13 31 0x3ffdfe8fca7c73e39fa0ff98003fe9fa2f767a8bed1feeffc81fc67a76f3c0921c35a3637aacf74eca10b30cb7b46e2363024 else 0) else
 (if t=579 then m9v 13 22 0x1ff8fe47df3f3a0110067ea3af1944c357363f39d7c9cf38ab41dfd0dcf527b905dcafaa else 0))) else
 (if t<582 then
 (if t<581 then
 (if t=580 then m9v 12 22 0x7fe7f27de7e27fe8027ec76e68065273c7d676a5263f86a47e76fc56873c77a7da else 0) else
 (if t=581 then m9v 5 11 0x46109cdcd77573 else 0)) else
 (if t<608 then
 (if t=582 then m9v 7 16 0x8322bdc9d122dad142145a1260c2 else 0) else
 (if t=608 then m9v 13 24 0x7febf35d9cca95b73479e80ff182447ca9614c2908410a2a16aad05d0ca0b124fb13c5ae340fee else 0)))))) else
 (if t<1056 then
 (if t<1024 then
 (if t<612 then
 (if t<610 then
 (if t=609 then m9v 11 23 0xff5f2ba66f2e99f2bfd8312badfdf2a050f23ae3be5f54a154bab951d236bfd else 0) else
 (if t<611 then
 (if t=610 then m9v 9 16 0x7d340ec5b5f3f5c46104aa5fcd14138dd2fb else 0) else
 (if t=611 then m9v 8 16 0x7d683b2c597a71320b567c6844777380 else 0))) else
 (if t<641 then
 (if t<640 then
 (if t=612 then m9v 3 8 0xba37dd else 0) else
 (if t=640 then m9v 7 9 0x4494e9d4add3abc2 else 0)) else
 (if t<672 then
 (if t=641 then m9v 3 8 0x65def3 else 0) else
 (if t=672 then m9v 3 8 0x65def4 else 0)))) else
 (if t<1027 then
 (if t<1025 then
 (if t=1024 then m9v 18 33 0x1fff27fbe1f7ec77885ae8e64191aec07958dfd3e7fb81ef7a692d90c8e2e6b5328f731c1fcbd80cb2091c7b2e5b57371399e9aa8538e5cf29d22620f87fc0233299a6d1ed6e89365f05d else 0) else
 (if t<1026 then
 (if t=1025 then m9v 18 33 0x1ffff7ff81fe8f7df59e71b75b39dd337cca9fe707ff79fd0a7b319c8606c8b5cd747c209fe2a8236639009fd7275a28b68a04388f17f1830dd89e79168140a7217c29ca35ce8fd7603ae else 0) else
 (if t=1026 then m9v 17 32 0x7fff3ff49fd1afa887acebd9b1f89aff867fff3fe89fb38f9cf7c723f2a5fcd0ff7f81ef464f673ed383e8c68414d23c5d8b69dc984ed3a05c53900c3bec884a3dc104fb else 0))) else
 (if t<1029 then
 (if t<1028 then
 (if t=1027 then m9v 14 31 0x1ffd7f71f5f7ad1ecc7e71ffb8001ffa7f61f947e02004815200c81b62cc99ca6508d561308bf2d7cc48257c82825a1b2622618c8a02e else 0) else
 (if t=1028 then m9v 14 30 0x7ffdff87fa9fec801600880020007fc9f987bd5f15804201b7eb1dd86c15b417869f7c721cf9c25b58b47f319a13de99e67335ea1 else 0)) else
 (if t<1030 then
 (if t=1029 then m9v 12 30 0x7fe7f07d27c97ea7ff80080080682083181881a80a7e170c56651a6a87a071d37413557a7cc6b143264b7777a0 else 0) else
 (if t=1030 then m9v 11 30 0x1ffbf87d2f91f9bfe801002044338dd16e0c401804fbdc4332720fca32591b75149f94eec3f27246427 else 0))))) else
 (if t<1090 then
 (if t<1059 then
 (if t<1057 then
 (if t=1056 then m9v 15 33 0x3fff7fd8fd65e8a38816a28de59e8c3fad7fbcf7a19fd9f3d27328f95c53bf71833d271e9994d898554fafe4b7ecbbfae5557a0875222d489145658bbea5 else 0) else
 (if t<1058 then
 (if t=1057 then m9v 15 32 0x7ffeffb9fc13e4c79dcf4f1f763fdc7ffcff01f1e3abc712cecd9f3a3fca82b1246eadf55f29309060644f68a0eead4ba20944f92c9f3219a43a40b6 else 0) else
 (if t=1058 then m9v 13 31 0x3ffdfe8fca7c73e39fa0ff98003ff1fc8fb87d9bf99fe8ffa81f467278d3ca8efc212399849d79ceb209d351be547de395043 else 0))) else
 (if t<1088 then
 (if t<1060 then
 (if t=1059 then m9v 11 22 0x1ff3f27bef9e024037dcdf956a896c8fadb995105aaf1fc3072f6cc1c1bd8 else 0) else
 (if t=1060 then m9v 10 22 0x7fdf97bdf17fe017e1c75b9616e1ef6fcc71296e7e18e371a071ded else 0)) else
 (if t<1089 then
 (if t=1088 then m9v 12 24 0x7fe7de7345c64f46147807f683094bb16b0a93481c8e2c6be78a8c834980bc58b68f07eb else 0) else
 (if t=1089 then m9v 11 23 0xff9f73c474cf11f73fe8231f2a056094f0822a59cc953920c485a8112a23400 else 0)))) else
 (if t<1537 then
 (if t<1120 then
 (if t<1091 then
 (if t=1090 then m9v 8 16 0x7e7052496a7f764b2e6480705576787f else 0) else
 (if t=1091 then m9v 7 16 0x7ee14a466f9da632c9fb858f1e40 else 0)) else
 (if t<1536 then
 (if t=1120 then m9v 5 9 0x119c1f2d52b1 else 0) else
 (if t=1536 then m9v 15 33 0x3fff7fd8fd65e8a38816a28de59e8c3fad7fd2fa59bf229d44358b1d1d5f3f98820516e24f244987de4fa02355dea8d0453102023cd4cbc110c863fabf2e else 0))) else
 (if t<1568 then
 (if t<1538 then
 (if t=1537 then m9v 15 32 0x7ffeffb9fc13e4c79dcf4f1f763fdc7ffeff69f793cdc770cf3d1f6e3fd481e118b67204da48ab102963545ef3d2993482042cc76babb1a8a36340bd else 0) else
 (if t=1538 then m9v 13 31 0x3ffdfe8fca7c73e39fa0ff98003ff9feeffa80ac061fe2ff881b458a66d3248a9c10a385822d67cd82043357c00487e39705a else 0)) else
 (if t<1569 then
 (if t=1568 then m9v 11 24 0x7fefbdcd2e34f4c29e03fb831296c357490901a39634e4949a0acbeb8f10a363f1 else 0) else
 (if t=1569 then m9v 10 23 0x1ff7dde274de27ddff82642aaeba9460c8b6decee7282648ab22489200 else 0))))))))
theorem dFv:Has 17 3:=
 m9x (p:=naM) (by decide+kernel)
end aaa.adI.c2Q.dFm
end
section
namespace aaa.adI.c2Q.dFm
private def naN(t:ℕ):ℤ:=
 (if t<514 then
 (if t<68 then
 (if t<33 then
 (if t<8 then
 (if t<4 then
 (if t<2 then
 (if t<1 then
 (if t=0 then m9v 24 33 0x80071c806f9082b7f088b7408f61e48ed120875b4881c8e0802e7c7f6b407a9ac06c4e705c63c05f70b072d2907e7c308025307beec06250783230c82b3fc0605fc07cc890765c58506a703cce206c9e207ef11075fa10670bb87c23e07c2688800550 else 0) else
 (if t=1 then m9v 22 33 0x2001c78071c20b24888d1823ba4c8ceb8213d3080af020038e7f1c81dec706145c11a50046fd018e4007a16420000079e1c14f2780cad80059804e8661e7410716c20dfdd8199041899a07e5c01c0bbc57a6a1e58b8796ba1ff3f8 else 0)) else
 (if t<3 then
 (if t=2 then m9v 19 33 0x4005b80aab07ffa2ffd48e3088cc4f38f1e3903f55680aab0dc6668dd53fec86aa4b8e81aab03f1c886389586c7b0c8f119691feef4e462c6f571b0bbc3747fba05553f1c8767271ea8ddec3c138d else 0) else
 (if t=3 then m9v 21 33 0x10000d80088c0238e04885049f081eed3fdb09fb7b0ff6c2809c6c2f5de59aad51504a1a89442791fb610ff1c8852785263d777823c44eca19a5c159862e3616e2c5ce91dcecbe2060b111a3e9667dc5139a069ef0271a else 0))) else
 (if t<6 then
 (if t<5 then
 (if t=4 then m9v 20 33 0x80001800f780b39834688792a88a5483e5c7fec87fc728097f85d6396b98ab098a61fc8b5307fd287f77886062ab175ef6e1f7512aa11b843cb8e192c5071e6d0fa8554824c48b5b29f55d8f2548291581fca else 0) else
 (if t=5 then m9v 18 32 0x803ce0ad78c4726f3da055245c8833e200547f94df25776ae1da387bdd1e9487d361fd2881b52364daaffedf7e91d1e09278662a9de3ce2de9be883012171f9aaa65228819360d70 else 0)) else
 (if t<7 then
 (if t=6 then m9v 18 32 0x80232061386b1e3b2990fce265c8273201347ecc1d32d57e8cec3a451ed9f507c09200707966d48a61032837db50b01e74e73a892e8241d9da82e7ee69e1e874bf5f8277fc160193 else 0) else
 (if t=7 then m9v 17 32 0x800e404ee0aff0c55873bc2196046100707efd3b1256afa77724253b3999f20101507a7dac3e8637e0f0540afba069e358c5055570af0c1efe106898da8bdbc61b070046 else 0)))) else
 (if t<12 then
 (if t<10 then
 (if t<9 then
 (if t=8 then m9v 17 32 0x7ff23fba1f778f7e87c1e3ef61fc10ffac809a4292242b932f8931643e2207e100e085da53acb68d594f887f53df6a4719a782e9a1477e1f7092fbebc3644bea30590302 else 0) else
 (if t=9 then m9v 18 32 0x7ff91fee87eef1f7e87e0f1fbd87f821ff978077210d88ebd2638894dd221e881a42003883e926b5ac05aaf2d090d4a02928a172bc82bd82a3bf07fdd22c309b6d2187284ad2033a else 0)) else
 (if t<11 then
 (if t=10 then m9v 16 32 0x7ff97fba7eef7dfa7e0f7ef67f887feb80a185da9523a506a02f8ce881f87fe484e5a220d39ed2399a6a82928c24b911cac9927c807e8d0ba08a862e85da80af else 0) else
 (if t=11 then m9v 15 32 0x800b00ca061c17282c7030e03640217f3ef2199d2aac25b7ee019ef23fe479daab806198b1958aef789cc822372a86b521fad3bd86ac4e309ff83f13 else 0))) else
 (if t<14 then
 (if t<13 then
 (if t=12 then m9v 15 32 0x8007008e0514179839d049a03240117f6ef4a5a832b6c59b4dec1f323ffc7d38d69919d1b065464ee39fa73c646b2cc9a1f1d432d8dc6f336173bfd3 else 0) else
 (if t=13 then m9v 15 32 0x7ffeffee0034050815d02120063ff8802f02a60dd41d48145011202e400482fd268aa054ace7200f2ba30d5c14c0bcfea1f27492eab5f076e241c063 else 0)) else
 (if t<32 then
 (if t=14 then m9v 13 31 0x3ff5fc8f9c7ac3e01fc1000800407a1d129499e46820610007ba3230f645cc49a3a21e58c504682371e6901c7ca34260c8f72 else 0) else
 (if t=32 then m9v 22 33 0x2001c78070560aff588d4ca3e3508ed46a1cb4481aa9200aaa7f5561e7249692b0158a80588c51baa647d55820071c7b64f1797a327c7b47faaa5c630df139d74cb1920cc530ff79a94947ef1d9ce2cb608b45edfa97acfa5fff9e else 0))))) else
 (if t<41 then
 (if t<37 then
 (if t<35 then
 (if t<34 then
 (if t=33 then m9v 20 33 0x8005b805a38233186ee88b8d88976e82c147fc727fe7a7f8897bbc07050a615745cace68a0c791187fbbc7cfa86a1dd4658f3f2be657ed7bef377c7a55f194436f73bc87f8e47422e6101f7e2da79945803e9 else 0) else
 (if t=34 then m9v 20 33 0x8000d800cf80555811fa81eac813327f58a7efa67fc58807438472590e5c9e3d897760838e07de487f99a839b099eefc28bbc5a2497b1581aa9879faa41d7b3a2994fc48140284d988bfcd86f9e8034d80d34 else 0)) else
 (if t<36 then
 (if t=35 then m9v 19 33 0x40001800a500e4e0849425fa8538f03dc1fe043fe1480b9b0e3766d7b59794ac3f519d51fe683fbae864795a617d3b9fe46aab803083f6395b62fdbe676f4cc52091a45dde9f4991acf20b42c0cf8 else 0) else
 (if t=36 then m9v 18 32 0x8016203f784886295f8c0a6195a80f71ffd08029607398830a4788914e211967f671fe5c82ebe5650ba4eb005d93d9a072287f6ea875c322e623e8196220bf995562b66830960638 else 0))) else
 (if t<39 then
 (if t<38 then
 (if t=37 then m9v 17 32 0x801c409c615a318058dd9c3e52079700607f343c51d97fea80e5aefb83b9f54100007bf5b2278f41072c25d0d3d46de7d0d29d679bb8869fb90ff6a85c73fd2e0bc300d2 else 0) else
 (if t=38 then m9v 16 32 0x800e809b82a985dd86c183e58111802d7f1b77675ff8462c4c746b4c7d0080777acb5b44211e106142d77453799866cb5a935c9e7be684c5913179ed87da7fb7 else 0)) else
 (if t<40 then
 (if t=39 then m9v 15 32 0x7ff2fee9f77bdfa7c1efbd9fc13feb809b0a4a42bccbe93170f8a07e404d85db4f4f66560d078baee66520f177fa4909a1ee85030d33d0f524b0c09a else 0) else
 (if t=40 then m9v 16 32 0x7ff97fba7eef7dfa7e0f7ef67f827fe5808c850891f09ef49a868ac681f8800e84679e84c9d4c5dd92c2808c8b83b655c6e08f967fba8d35a132862e861980bd else 0)))) else
 (if t<45 then
 (if t<43 then
 (if t<42 then
 (if t=41 then m9v 14 32 0x7ffdff67f65fb67ee5fda7fbdffd808e14e93668c29f5632281b1ff683ee6fac5530ee93f20798a52c53bec6276803a337a03608c871a003 else 0) else
 (if t=42 then m9v 14 32 0x800600a809e04a811e02780560067f91ef870e19446811d687d91ffb7cbda4e45a0f4f5f0dea37b11a43591d9127dda01e7fa9d98830dfb6 else 0)) else
 (if t<44 then
 (if t=43 then m9v 12 31 0x80180981f8328248088007f87a76854fa4fd6ae7c88017f97995a41c414562f905cabbb442072aa93dda7459967f5 else 0) else
 (if t=44 then m9v 11 24 0x80707a3b4e49bd1a20c4008211c2502c0218c6252708d8c831c3554e00e125ebea else 0))) else
 (if t<65 then
 (if t<64 then
 (if t=45 then m9v 9 23 0x40611189044201007c331109070401d08e2c2e200e85e361f0f9 else 0) else
 (if t=64 then m9v 20 33 0x8005b805a382373872428c99a8bfa685b00813e8801d47f79f7b20d6e1165eacc5f26a6fdd47ccd0800347c72065f713ba053603065b477d6b776b1c50ef73dc7370e147f9327419261a477d12e7a5c3801ee else 0)) else
 (if t<66 then
 (if t=65 then m9v 17 33 0x1000d8067c147a20dd1bd68b3b4127dfaa0ff448073c26464b653e7c8c8737bb1d1e0fdd083c44dc971e0394fc98e7c048e13d92985a117cf9020c2cf4a87087c5f9de0af03bc else 0) else
 (if t<67 then
 (if t=66 then m9v 18 33 0x200018006e00f58104608b78221601847f6a9ff4880a2618f097f16b052a5496277a7f081fe2c84e0e8ddddc47f8867a1a260b6b8ae0ed52fcd76670b081ca623dc9773a251c8239a0429 else 0) else
 (if t=67 then m9v 17 32 0x800bc043609bb0b31867ec1a0a0134ffd3806dc228a44d742969e19c4999ffa0ff3683ea4e67f2fa59fcd9763c0bde28eb68f2cda7cb74204fb16f59ff04479e13610234 else 0))))))) else
 (if t<128 then
 (if t<96 then
 (if t<72 then
 (if t<70 then
 (if t<69 then
 (if t=68 then m9v 14 32 0x80460bf8d52771a2824d284620137ec5d3d5ae11585131a8a7b21fea7b398773a4c9502d21b6282da8c0baad8067b3674ddc120b498f2047 else 0) else
 (if t=69 then m9v 15 32 0x800b00de078420d84b10566030400d7f6af4d5ad82d905f6ce5e1f8640207c7ccf2d03018cc4f2eebf9f4a3bcb70a2c531f11c4029874f4fe2423fc0 else 0)) else
 (if t<71 then
 (if t=70 then m9v 13 32 0x7ffbfd9fb2fb67dcbf69fdcffd805c17a2631d28aec23a049014835cbbaca12675aeb85e479b67ed5b6b1e3b4b8e47c04a68affd else 0) else
 (if t=71 then m9v 13 32 0x7ffbfd9fb2fb67dcbf69fdcffc80ec44a7df706b1bca1a0d900286bd7cbd4dded9b8c00e491b09f35c9d1fcb2e9bc4c39a32f011 else 0))) else
 (if t<74 then
 (if t<73 then
 (if t=72 then m9v 11 24 0x8090a24e528a291ba063fe8312d6dcd44774f72335fac4ad79f4ccabe2ece48bf2 else 0) else
 (if t=73 then m9v 11 24 0x7f8f61b22d85d4e21f44007d0d44f408823ed42144bd7ee7b1d7cc7b6eda648bef else 0)) else
 (if t<75 then
 (if t=74 then m9v 10 15 0x1ff6f4c01118090f40c08dc702a6dddb998df6 else 0) else
 (if t=75 then m9v 6 16 0x7d938c62075121481d5da7df else 0)))) else
 (if t<100 then
 (if t<98 then
 (if t<97 then
 (if t=96 then m9v 17 33 0x1000d8067c147a21491dba8e5e4379e060f00417f923e0d5c77aca366270b6d99ec00ffa97d26358a926288ee06fad3f909db0aa07e3f673cefa03d6e15d594340249de89016a else 0) else
 (if t=97 then m9v 16 33 0x800180118073818c82d58282809a7fa67fe3809e862c97e0ab68a24485907d147f6f8454a02dd4f6d9fb9cca81968975af54c5a9999c81d787de94ff88f5822a811f else 0)) else
 (if t<99 then
 (if t=98 then m9v 15 32 0x80070092055418b83850311ff93ff180df1146867df92b7932211ff43fb686455d67e98fdec9dc0ff6a44eec6ffddf353a02dcb6cbcf514322dcc084 else 0) else
 (if t=99 then m9v 14 32 0x800e0228266159864a0de80b6001801e05285ea33c8caa0e47fb1ff281522c99cf63d16899ddb89f2e17caedd827d06619c2de03390e9fff else 0))) else
 (if t<102 then
 (if t<101 then
 (if t=100 then m9v 13 32 0x800c02e06106983c41160270027f93dedc2ec9a681bb39fa90057d63741438704421389a0b52bc9572d19e852afbc13c6e4acfde else 0) else
 (if t=101 then m9v 11 17 0x40380103e0330141cd9231e3ad52b31ddd38ed8f2a813f1 else 0)) else
 (if t<103 then
 (if t=102 then m9v 10 24 0x80e1e9d6deb3e548320084a89d8f4a8a1f28f741e9e067de6dcc5fe94dfb else 0) else
 (if t<104 then
 (if t=103 then m9v 9 15 0x405d68729346398bb89e9d34edc3666efb else 0) else
 (if t=104 then m9v 9 14 0x1c8741e3223b8cb81f1c94ad43825afc else 0)))))) else
 (if t<161 then
 (if t<132 then
 (if t<130 then
 (if t<129 then
 (if t=128 then m9v 11 33 0x40182119aa8667ce153a2c40980104232490698811823ec7f0fee35ca27def5ddc3037c77122a37b72d63e0d46f else 0) else
 (if t=129 then m9v 14 24 0x80620f08e926c097021907f71ff08252487af56a2a7cc5ecb8932c79c34e0687e62483b02a0bd8baa019 else 0)) else
 (if t<131 then
 (if t=130 then m9v 13 24 0x804414227124c90842d2010ffc818461e77f1b6679bb4e28d705c66b911f05323c273f3e464ff1 else 0) else
 (if t=131 then m9v 11 15 0x103e01af23f2d9e33649d6ab21df541eccf167d3f1 else 0))) else
 (if t<134 then
 (if t<133 then
 (if t=132 then m9v 9 15 0x4161ae253b8e2d87dbb51e947ea3e680fb else 0) else
 (if t=133 then m9v 7 15 0x1060b246de363d6c1e52e8f683f else 0)) else
 (if t<160 then
 (if t=134 then m9v 8 14 0x764e3a6c8ab1a852769abc76907f else 0) else
 (if t=160 then m9v 12 15 0x81982d7065b7747882b07be36e87b09a9c9c80f95e80f else 0)))) else
 (if t<192 then
 (if t<163 then
 (if t<162 then
 (if t=161 then m9v 11 15 0x103e02afc40ed963263fd5aba1dd53be90f76783fb else 0) else
 (if t=162 then m9v 10 15 0x205815ba5bdd387aafb5db07b25fc11f1931fb else 0)) else
 (if t<164 then
 (if t=163 then m9v 6 15 0x219667df8afee4827e61a1f else 0) else
 (if t=164 then m9v 5 14 0x1c61325aca1d5e3e70 else 0))) else
 (if t<224 then
 (if t<193 then
 (if t=192 then m9v 10 15 0x205815ba5bdd387aafb5db07b25fc11f1941ff else 0) else
 (if t=193 then m9v 7 15 0x1060b246de363d6c1e53e8f283f else 0)) else
 (if t<512 then
 (if t=224 then m9v 2 6 0xe8e else 0) else
 (if t<513 then
 (if t=512 then m9v 22 33 0x2001c78070560aff588d4ca3e3508ed46a1cb4481aa9200aaa7f586de7ac369c8815eb4c5a9369c01ac7db35a007ec7b72117b9c3299abc88b6c5cfb15f12317528812a07b348075aa2787edb19d202e632835ee2ea7b6dcdffe94 else 0) else
 (if t=513 then m9v 20 33 0x8005b805a38233186ee88b8d88976e82c147fc727fe7a7f7e17b5676ee7e5f4da5c37e69ffc79de47fcda7cac867fbd40ff13953462b717b88d7796e559eb4378d711bc7f27e7533e63e897d65c7a96b8023c else 0)))))))) else
 (if t<641 then
 (if t<551 then
 (if t<522 then
 (if t<518 then
 (if t<516 then
 (if t<515 then
 (if t=514 then m9v 19 33 0x4000d8019f0155608fd41eac82664fd629f7d33fc5880c350ee5670f35937ca6f3b0b321f1293fa76864a95a08fcb1ffb6c8a731b049a63697603a3db54f47a32072b449a696b8318922033140bfc else 0) else
 (if t=515 then m9v 19 33 0x40001800a500e4e0849425fa8538f03dc1fe043fe14809cf0bf8a5c09556a7a538d15999fe683fc1c85979500bf9c6776c3ba639f0703233785f3f5db7dd458d2077dc52f49bb9f18ede097a40c74 else 0)) else
 (if t<517 then
 (if t=516 then m9v 17 32 0x802c40fde2443295f9814c656a07b8ffd0802040d1e22c72aaa95c4c23c9f9eefe7084a6d10c372fdd19ba36c41d0231c583d1ed43574820bb715caa459ca76e0c110638 else 0) else
 (if t=517 then m9v 17 32 0x801c409c615a318058dd9c3e52079700607f2f3c38d94f2a53459b4b80e9f504ffe77bd7b1a20eb207534631e3e21de1c4c1c75db8ba985fe08f6d67a7e40375ff8b010a else 0))) else
 (if t<520 then
 (if t<519 then
 (if t=518 then m9v 16 32 0x800e809b82a985dd86c183e58111802d7f2a77fd62414a82507f6cf07d2d80597b255da028661e935181780d78395eab52c066367d757ecc813f7bc2831a7fef else 0) else
 (if t=519 then m9v 15 32 0x7ff2fee9f77bdfa7c1efbd9fc13feb809b0a4a42bccbe93170f8a07e403e85db4ec368864c78666f69a4836aa1eb3f1c39f62cc5cbe75129a32fc0bd else 0)) else
 (if t<521 then
 (if t=520 then m9v 16 32 0x7ff97fba7eef7dfa7e0f7ef67f827fe5807d84728fa79a9e967b892281c1800e840d9bdcc312bfed927280e68a48aff7bed490047ffb8afb9b24864c847f80d1 else 0) else
 (if t=521 then m9v 13 32 0x7ffbfd9fb2fb67dcbf69fdeffd80cc3aa6a75dea91c83a09cffb85fd4e39adcb6a1541be3ad89dd9ecb060311f7a6cc3721c1017 else 0)))) else
 (if t<546 then
 (if t<544 then
 (if t<523 then
 (if t=522 then m9v 13 32 0x800c02a04f04a823c09e02b0067f4bca99f6ab65b03811f16ffd7a6ac987e836d586bd75d2294f32d2f19f92f136ca39fdfd8fd2 else 0) else
 (if t=523 then m9v 11 31 0x100604c1f86509204400800fdddeb4964ae61fa4008533eeeeca35c2e3a5ef5dfa6fade5d2fd9b12a4dc14 else 0)) else
 (if t<545 then
 (if t=544 then m9v 20 33 0x8005b805a382373872428c99a8bfa685b00813e8801d47f79f7b2446e3aa5f66660a7a714637d48c800a27c6a865e7b3bcab3612064ec37d213770aa533c340e8f700347f51275656650ed7cc907b3fd800d1 else 0) else
 (if t=545 then m9v 16 33 0x800d80cf851e906e9bd69676849f7d507f448079854f9595a28e85b85eec6c297e3e84b2a238d772d6ae97787db385b695f8a2a5a840834b759a634090fc731782d5 else 0))) else
 (if t<548 then
 (if t<547 then
 (if t=546 then m9v 18 33 0x200018006e00f58104608b78221601847f6a9ff488086e14a593c8691949ec8620727f291fe6d8436e79cecede34f059cf9e09c7895eab62bc224e62b98172e1d889346e20d58198603c0 else 0) else
 (if t=547 then m9v 17 32 0x800bc043609bb0b31867ec1a0a0134ffd38051c19ca33cd329c970743709ff2eff4a8340cbdf2fa69868b95cac0e96207b5297be834ae0a04fd0fcf9694c43a20b07022d else 0)) else
 (if t<549 then
 (if t=548 then m9v 14 32 0x80460bf8d52771a2824d284620137e9dcd954c8e7a46f99b07ac9fe57a49681280c8ce47a9d727a91d508385c657e561d1a25a176898206a else 0) else
 (if t<550 then
 (if t=549 then m9v 15 32 0x800b00de078420d84b10566030400d7f74f59db39af02621ee811f8dc0167cb8d2111689ed05dc0f3b5ed4b676654ed7f1f7a40928604f88a0e8bfe3 else 0) else
 (if t=550 then m9v 13 32 0x7ffbfd9fb2fb67dcbf69fdcffd805c17a2631d28aec23a04900f835cb6acb5415739bc1e34d815cebbebdf172e2bbdc1b2393011 else 0)))))) else
 (if t<581 then
 (if t<577 then
 (if t<553 then
 (if t<552 then
 (if t=551 then m9v 13 32 0x7ffbfd9fb2fb67dcbf69fdcffc80c4382659594a6f47ea0b300285cd4338b1bef9b8c0ae3ab8a7dad4a99ffd208a89c3d61d101b else 0) else
 (if t=552 then m9v 9 24 0x814529d94c54de0cff86567bfca904024db6e5b95fb3ec8bae4efc else 0)) else
 (if t<576 then
 (if t=553 then m9v 10 24 0x7f9ec6c96c5d5c47d2007d1a8424b44b9d47ede4661687b622911d5875fc else 0) else
 (if t=576 then m9v 16 33 0x800d80cf851e90a49dba9cbc8de7830780417f107777613246e4450e5eea77d17fcf79b6522e08d801b656407c446ddf23b200ef6b768060654a3c047d7771fb80ca else 0))) else
 (if t<579 then
 (if t<578 then
 (if t=577 then m9v 16 33 0x800180118073818c82d58282809a7fa67fe3807884b1922ca10e99f883ec7d987f8c83649907c1dec635977c817e8711a2c8b35d9499817584cc8ca186d9808e80d0 else 0) else
 (if t=578 then m9v 15 32 0x80070092055418b83850311ff93ff180af0d86694d8c0aba11aa1ff2bfc285214ba78d0f3e69eb503223346087de1d3472050471da641122e180c07a else 0)) else
 (if t<580 then
 (if t=579 then m9v 13 32 0x801c08a1331598c9437a05b001800c05a1211838cf4171fc4ff3818466e8f13646fa3c72281741d333f71f852d9c13423a3db013 else 0) else
 (if t=580 then m9v 12 32 0x80180b8308698788458138027f378563e4e45486ea7d78037b25e829812a3847107d17a872d54e7a68e4aac77c8f07f2 else 0)))) else
 (if t<609 then
 (if t<583 then
 (if t<582 then
 (if t=581 then m9v 10 17 0x202802057f18d4c1be89edcbed7b78e7ad41e8989fb else 0) else
 (if t=582 then m9v 9 24 0x814529d94c54e2110086567cfeca34123d95e34820126b1c162cff else 0)) else
 (if t<608 then
 (if t=583 then m9v 6 14 0x6c8018977b8472ef97a5f else 0) else
 (if t=608 then m9v 12 33 0x801810866950a67a7094e8588097fa7d578871f66862c7407f37d06c151b5587617f373842f37b89583e6894a08ab746838 else 0))) else
 (if t<611 then
 (if t<610 then
 (if t=609 then m9v 13 24 0x80942d2577510a2844b1fcaff4837cd5719d87a8953e822b372bcf8c4e1fd522dae5c24628900f else 0) else
 (if t=610 then m9v 12 24 0x80683c8ea9b998c8878067fd82491aacea187417938a7b88c917987d4965bb17fc8ed7fb else 0)) else
 (if t<612 then
 (if t=611 then m9v 10 15 0x2057fd9c515ca892cdbbd8c7a671cc5e995dfb else 0) else
 (if t<640 then
 (if t=612 then m9v 7 15 0x1061bc62ee259c6e5f4dd0fe63f else 0) else
 (if t=640 then m9v 10 15 0x209845aa4cdbf8bb13d8da079297e92099f207 else 0))))))) else
 (if t<1061 then
 (if t<1028 then
 (if t<1024 then
 (if t<643 then
 (if t<642 then
 (if t=641 then m9v 10 15 0x205805a654dcb88ac3b9da07a26bc71f5941ff else 0) else
 (if t=642 then m9v 7 15 0x1060b246de363d6c1e53e8f67bf else 0)) else
 (if t<672 then
 (if t=643 then m9v 4 14 0x9dfa734d951968 else 0) else
 (if t=672 then m9v 7 15 0x1060b246de363d6c1e53e8f6840 else 0))) else
 (if t<1026 then
 (if t<1025 then
 (if t=1024 then m9v 20 33 0x8005b805a382373872428c99a8bfa685b00813e8801d47f79f7b27b6e63e602006228a72af27dc48801107c63065d683bfe43672464a777cfed774f6551d743a9a6f8787f2477678667f8c7ca337c03c8002c else 0) else
 (if t=1025 then m9v 15 33 0x400d819f147a8375bd6aced127dea83f44801704362bc46a064c47bb17b13eac83b93573031d9b47d18eae60bf42ac88dd501206fb6b74cd52cf9b144235 else 0)) else
 (if t<1027 then
 (if t=1026 then m9v 18 33 0x200018006e00f58104608b78221601847f6a9ff48806b6105a8f9f672d698476196a7f4a1feae838ce65dcc184314c397c86079387ffa9a6fb7dfe53de81126190e905761cd9814f60371 else 0) else
 (if t=1027 then m9v 16 32 0x8017810d84dd8b318cfd8682809a7fd3806b84429161a2a29fe9891e7f5e7f5e852ea574e2a0eb7da4f583638cb8c03fe369a73082238aeca0578fb782fb8223 else 0)))) else
 (if t<1056 then
 (if t<1030 then
 (if t<1029 then
 (if t=1028 then m9v 14 32 0x80460bf8d52771a2824d284620137e75c754eb0b9c3cc18d67a71fe079594a015a06865545e9b74c155f5c49ec07fede4a7d2a1e57fda07e else 0) else
 (if t=1029 then m9v 14 32 0x801603783c220d8962159818200d7efdd995cd907449a1a907caa00c79e954c14f439e4fa9e3774b13923f499447dede7b75b1ec780a1ff7 else 0)) else
 (if t<1031 then
 (if t=1030 then m9v 12 32 0x7ff7f67d97b67b97da7ee7fd80b85e9319d295d88e82480a86bad0e6ed378677a194ce21fb18fe7d19cac838a88ed81b else 0) else
 (if t=1031 then m9v 13 32 0x7ffbfd9fb2fb67dcbf69fdcffc809c2ba4d34229c2c5ba08d00284dd0b34319c597f40c62fd6efc91ca2200f1839d8c3ca12301f else 0))) else
 (if t<1058 then
 (if t<1057 then
 (if t=1056 then m9v 17 33 0x1000d8067c147a21491dba8e5e4379e060f00417f7e3dae5bd4ec392629db89b9f344fff57c90338e8fe10761867893eb59dc18a632419a39409fe5ee8dd629d3ed61e9770066 else 0) else
 (if t=1057 then m9v 15 33 0x4001802301ce0c642d585050269fd33fe380a50cda63c56b4a3590921f0e3fa984e947db77f71ffa1bd0412284d86cc80b3cba07bc2f28f4f1435ff54099 else 0)) else
 (if t<1059 then
 (if t=1058 then m9v 15 32 0x80070092055418b83850311ff93ff1807f09c64c1d1ee9faf1331ff13fce83fd3a3730fe8ac9ae7041e258d777c5232e6a04fc46497eb0fd60bb4070 else 0) else
 (if t<1060 then
 (if t=1059 then m9v 12 32 0x8038228999599928de82d8017fb7da7a67ca8127d47d87f480c87c9b19d079b7be86facdcd48ec7ff8ecb138b789d81d else 0) else
 (if t=1060 then m9v 12 32 0x80180b8308698788458138027f478f66552e58d7067da8017b860a31629c56c79478c61a57a6867dd7ef81a7b98317fc else 0)))))) else
 (if t<1536 then
 (if t<1090 then
 (if t<1088 then
 (if t<1062 then
 (if t=1061 then m9v 8 17 0x8180817c59406b8bbcbf5677a2da789a7f else 0) else
 (if t=1062 then m9v 8 24 0x818aa7cac59c848086acf2f8aa848dbed396818c9c848480 else 0)) else
 (if t<1089 then
 (if t=1088 then m9v 12 33 0x801810866950a67a7094e8588097f479a6ac5ae58465477c7fa7a85951fd2006407de6e92960e875881a6463b780d713816 else 0) else
 (if t=1089 then m9v 12 24 0x80c8789d2b60ae08c87ee7f884aa31dd6e0c9997fe8b9bc1d6093c80a8e2a5986086b807 else 0))) else
 (if t<1120 then
 (if t<1091 then
 (if t=1090 then m9v 11 24 0x8090a24e526a1116a023fe8312deefdc686cfb226591c43099fcc7ea9f03625bff else 0) else
 (if t=1091 then m9v 8 15 0x817f68557488adb3647b99c37a937f else 0)) else
 (if t<1121 then
 (if t=1120 then m9v 8 15 0x82846e54728abcce6c7aa1dc839b82 else 0) else
 (if t=1121 then m9v 7 15 0x10602d38d63e8deb1dd6f4fa840 else 0)))) else
 (if t<1540 then
 (if t<1538 then
 (if t<1537 then
 (if t=1536 then m9v 17 33 0x1000d8067c147a21491dba8e5e4379e060f00417f743d7edb838c04062b4397c9f6e7001b7c4532918eb006bea64fa3e821dbf0a772425ab8139fcb8ebc866983e825ee6f0032 else 0) else
 (if t=1537 then m9v 14 33 0x2001804607386322d58a0a09a7e99fe380b21bb9b12c5aa5820a47a81fc68612af3f123d98a62a0598ceaf6eda429a081ca1dc933e3877f82077 else 0)) else
 (if t<1539 then
 (if t=1538 then m9v 14 32 0x800e02482aa18b870a0c47fc9ff1809e1819776b1ca77a2f07f7dfda85b2a3fea9fc9ca79e0d18d4b063e1ba92c81ca2c89ed635182ee068 else 0) else
 (if t=1539 then m9v 10 32 0x80e22a6759e4ade8b6017d59e2f0112194c739f57a1673996a705f47a1fdc8b0e83dea9a2ba7ea21 else 0))) else
 (if t<1569 then
 (if t<1568 then
 (if t=1540 then m9v 12 32 0x80180b8308698788458138027f579968c5785d27227dd7ff7be63239239266e7d67735864e972e7f77846fc7dc7dc800 else 0) else
 (if t=1568 then m9v 13 33 0x1001808419a2a1267938453a0b10097f73d7dba0c3d65039f1f710017c031c4e026bc67a3ee9d629983a838d9fece5a5efbea5e6b005 else 0)) else
 (if t<1570 then
 (if t=1569 then m9v 11 24 0x80d0f274db0ae1191fbbfc84b45b74726a1f04a2758cc93302064429610be09c02 else 0) else
 (if t<2048 then
 (if t=1570 then m9v 10 24 0x80a1493a93a122d809ff8325abc3029520686e8ab263680e1c9320c83200 else 0) else
 (if t=2048 then m9v 13 33 0x1001808419a2a1267938453a0b10097f43c919e8acc5de3a91fe90087ac2d408303a05e43e81cf88b83023521fb8e806283dc1ee1000 else 0)))))))))
theorem dFw:Has 17 4:=
 m9x (p:=naN) (by decide+kernel)
end aaa.adI.c2Q.dFm
end
section
namespace aaa.adI.c2Q.dFm
private def naO(t:ℕ):ℤ:=
 (if t<517 then
 (if t<70 then
 (if t<34 then
 (if t<9 then
 (if t<4 then
 (if t<2 then
 (if t<1 then
 (if t=0 then m9v 22 33 0x1ff5507e1455dd5826d6801bded082d8e238a50870e4203a707e9eb9cd6d7542c00e9ec851e3a1ec93884268202fd07c78e1a0952460a310b208653ae1f53587c9371bf60e64d0a1b44c07e41c1fa5b07b3625ebc9a7fa639fec03 else 0) else
 (if t=1 then m9v 22 33 0x1ff3a37db441d3eb06523c1795506e2382027b882fa82023d27e8861c7d904cd9a0a7f50421421d5f3082350201a407b5461794b02c8a60c49c06c51e1fca90783c816b4a04ebae1cb4907f3941e6524709d41f28107dfd01ff730 else 0)) else
 (if t<3 then
 (if t=2 then m9v 21 33 0xff8907d387393ef1790b4a6c6c6425f3dca620690100e387e48037ab810c6b2372e53e292bdea1a0e6c90071c797aca823042ed123c04c77900410339c95147d8212fe90bb407600276e570f61517be7e75edf64ffea7 else 0) else
 (if t=3 then m9v 20 33 0x7fd907e2cc7719f69a586216e6c9ec7bd8e803a88016c7ee1074ea65863a467f06e35a96500870547fbbc79b1a514a412e21392fc98c5287d206e68d2c63c207608359881c706c51c531d87ec5e78c4f801ea else 0))) else
 (if t<6 then
 (if t<5 then
 (if t=4 then m9v 19 33 0x3fff47fee2ff5d9fd903fec880fd901861fdf83fd287fefcfdfb5f9c1471f4b3d5d6b2ca29083f8147ba88be918e84c383febf0851bba1b92915e702617926c5a0f3c34b864c42b02491dbe540249 else 0) else
 (if t=5 then m9v 18 33 0x2001b80512063e841c2194785c420a347f941fdc2802e205bc873826c30b8882c7b0878d1f9747d319ab28554c2162cc17da356472b88fed83c632620484609b65b53c82098a779620168 else 0)) else
 (if t<7 then
 (if t=6 then m9v 17 33 0xff827d0c38bd96b4298ba5c2fbb7e1ff08ff907e4737c4d0b622763287bb3c11e888fcb87b67af778b1da67af7b083fb49e71cbd0d52afc36fe05e2f1c169a3c0cd5ead90078 else 0) else
 (if t<8 then
 (if t=7 then m9v 18 33 0x1ff437dc91d471640e1634b63e09dfd17fcf2008c7eb55ced651b8ca6c22f64d7a9a7a881ff987d6a5b62c4de4d0c706302de8ac7f0a1e6a0728fdeb7a7ee4200907dc6a01a97ef3a0000 else 0) else
 (if t=8 then m9v 17 33 0xff907d60398c17b70a2d05e343af81feb100707e7838a5123f03a5c2c8c32d91f90101187bca309b0c1485c7c663e3ce91e898c48059723fc81f938f3506f0c41501ee810000 else 0))))) else
 (if t<14 then
 (if t<11 then
 (if t<10 then
 (if t=9 then m9v 16 25 0x7feb80007f58800095a8c6e0cc20965081507a1852b81b985d38c5588c0867b80bd80708a25881c05e7a337088f870088038 else 0) else
 (if t=10 then m9v 17 33 0x1002a80fc426ba31b722f28cacc1e320060ffac80934285e54016e6ad8836334a46e100e07cf73435543a90d7bc3c247119bd1061842fa34c7ba0b44d1ae4c52424c1d8bd0069 else 0)) else
 (if t<12 then
 (if t=11 then m9v 17 33 0x1000980364084e0a990741826140345ff58ffd6801fc065a1503350ebe6cddd5a3e7900647bfdb0d80ff3ce798bc46c70a1ba9e5b8829fbca3fa0bb4d27c4d4f41ad1dbcf0078 else 0) else
 (if t<13 then
 (if t=12 then m9v 17 33 0xffe87f703e9e1e384ebb878513eab1fef100147fac3e4e1d4b0f28e976851f5a28f100247bf9310f0f7acc890a6c544d51c7cc7abc38d146d5207ecdca058a141311e4a9006e else 0) else
 (if t=13 then m9v 16 33 0x7ffa7fb87e9e7c747b0d7c907f42803880177fd67e1c7bca8b68b4d2bb1c8f9480147b045b5832ba6cd0c0448e6c6d0a274c256e992c831a678d4a2c84a676748060 else 0)))) else
 (if t<16 then
 (if t<15 then
 (if t=14 then m9v 16 33 0x801480f0849c8bde90ec8cf684c880b47ff8808c851095e8b97cd960c4989020800c7d746dde62509912c8909022725c4248468c9a2484246e6459c683d879548054 else 0) else
 (if t=15 then m9v 15 33 0x3ffa7f70fa75e343ace77c8f961fd840007fb0fa39ec54a3cced5a6e256440007984a6a0a703d80dec53611a8d0f401e1d32f220334ac4e51026de3b403a else 0)) else
 (if t<32 then
 (if t=16 then m9v 11 32 0x7fefd9ec3b0760f82004008151568c5b8a811420040085143b4a6a89e10021e522b71322004288e711a05409 else 0) else
 (if t<33 then
 (if t=32 then m9v 21 33 0xffaab7e0b83b6af5aab00d0030780084310e211c61015547eb0db9c8214f246747ee574b3c1c7a216b6700fff7b4012ee388b324c6e2727574f40a5b5daaeea5b9644b2239b0edfdf76eda8169474bde25df2338ff850 else 0) else
 (if t=33 then m9v 21 33 0xffbbc7e68f3c2811b404ccef2071bca3f77820621d00a907f0083b25d5732fc8f8d65fb6541eca20fff1005b07bced309828d5cf4882b67fbe6414cb9d9a68a3f2847a113d7fba0127cec26e68a053ef949f1858ffe47 else 0)))))) else
 (if t<43 then
 (if t<38 then
 (if t<36 then
 (if t<35 then
 (if t=34 then m9v 20 33 0x7fe2c7ea1c7955c6f47c69b3671c187d5a680924802be7f28b77b016237854422713908ff0685b347fec87b5a85d8d22efdc49b56907dc85c047334042e42393c881c568141c719dc5ebb67f0287a90380111 else 0) else
 (if t=35 then m9v 19 33 0x3ffb87f942fbe61eb8d3ca7c7bec6fe801ffa13ff647fbc8fa661dc063d948962913f3921bd23fc347c7c0cb561167e3469ca4d8111479cd7221e0c3e349165020924382185ba6701561e6744018c else 0)) else
 (if t<37 then
 (if t=36 then m9v 17 33 0x10010806040ed213710ea28646413a9fe58ff0c803640d3221e94164c4de5e562275afcad7c5f3248120cd06a0cd674799dbc505cac2ac4cf4be131ed074474ec1e89d33700fc else 0) else
 (if t=37 then m9v 15 33 0x3fdc7ca0ded156322ac5810ed51fe7bfb87e08da48e8202b820f8d121da63e5c7a78b00070217358bd8fbd5ddc27ec44313c3a09538b053031081cb94054 else 0))) else
 (if t<40 then
 (if t<39 then
 (if t=38 then m9v 17 33 0xffbb7e623c065ae64c6d36b843d175ff7d002d7f0ebb83178127f70422eb27a9ed8affdd7e49b9de17682a68467a4bd1e5fff8fcaa79c93ec9dfb1b00a97e8dc09a5facb0000 else 0) else
 (if t=39 then m9v 16 33 0x7fd67e08765267255d0e66a778747fc1802a7eda74df569337e548f574d8817a809a7c25637437bb3d1073347c5d78ba5bd354d383b17eb7770169d3834f7a888000 else 0)) else
 (if t<41 then
 (if t=40 then m9v 16 25 0x7ffa80007f9780238e7eae9fb1c48e5480a87c2c62be3f786a66ae1a8984704735143155933281a46af25096846076b48023 else 0) else
 (if t<42 then
 (if t=41 then m9v 16 33 0x800c809082c4871a89fc873e8228800d7fe8805482a68c50a978d134c85892e080687bd8602a3d2c781dc65c90076c84239c1fd897ea834a661c466783f47596803c else 0) else
 (if t=42 then m9v 16 33 0x7fff7ff47fc57f667f177f2c7f8d7fde7ff97ff97f5c7fc38fdeb3afb69c8eb1802d7bc560163aef6c3eb7478d916ede2e9e299c91d982dd69f14ef182a97783803c else 0))))) else
 (if t<65 then
 (if t<45 then
 (if t<44 then
 (if t=43 then m9v 15 33 0x3ffa7f70fa79e38baf27868fae1ff1c0067facf8ddd6ac153b32f8112471401279dea4b0716ae32c431219da590a7d0e8b2ece0e6b1a7405d0765d46402e else 0) else
 (if t=44 then m9v 14 33 0x200380920b1872228c87e20c0808200080560b18f3ae78f5bba389a0200879f950c2b0a1b0f02268065d01d6089a9e086797b33742169738e021 else 0)) else
 (if t<46 then
 (if t=45 then m9v 14 23 0x200184b2818ce6327092820007b517e843f21e0d2825a06e90c8233125c886a1b4c56c205479f2015 else 0) else
 (if t<64 then
 (if t=46 then m9v 8 24 0x8189a0b8b0908080849cc8d0a080869eb09880848c888181 else 0) else
 (if t=64 then m9v 20 33 0x7fe2c7ea5e798f8708986d4307733c81c08823f4806187f1fc776ca6196a53f427231a92174878a8803407b55a5d6fe2db7244e408ba788585c73784434f63652a7d50a80db671a925d8507d8b27a4987fe2c else 0)))) else
 (if t<67 then
 (if t<66 then
 (if t=65 then m9v 19 33 0x3fef27e6c8f0b1db3bc337b470bf0fc25e04d4402507f058ec801757027e38779613897226643ffd079e20a4da0549b1da709b811123f1b8cf1543c1c9f907da207da35a764f6a0fd78ddf5740078 else 0) else
 (if t=66 then m9v 18 33 0x1ffb87f285ef8e75ab1c8c477261f924803ea00407f7b9eaa26df2dba0a93fc69d7b89df1fe5a7ad59655a289695821ac88e2c956e814b11922eda351b82cf1a97b4d892034b770a200fc else 0)) else
 (if t<68 then
 (if t=67 then m9v 16 33 0x8001800c803e80bc817881d881027fc07fbb80047fae81889776c450c3448c467e7e7aed59c22f0873b8d3f490666a9f18de133aa2f884da622f38fc854871a380a8 else 0) else
 (if t<69 then
 (if t=68 then m9v 13 33 0xffa7dc3a798f2b32673bdc1fdcfe07eb39ad42a597407b741bd8f4c7c5b288f22af9a5c3a19e64a7d549e8be042cdd327cd058d1038 else 0) else
 (if t=69 then m9v 15 33 0x3fed7e38ee7da6230456984f35dff8400a7ef6ec396809ab232d2b3c9e4940027ea6ec71840a6d85abaea8a08843c0845effc1f5840b280290741f594000 else 0))))))) else
 (if t<131 then
 (if t<99 then
 (if t<74 then
 (if t<72 then
 (if t<71 then
 (if t=70 then m9v 14 33 0x1ff47dc1d3c63996046309dd87fba00c7eb1cbf5050d3f5b5241f8b020527945353047488f88960266e14a361ef63b47efda1a49861b273a2000 else 0) else
 (if t=71 then m9v 15 25 0x3fff8000ff1201448d4b7f176c2437404e7b78baf0d0e33bcb7cf1a11b5a13dc229926ea0a0b3ea4a490729d8ac014 else 0)) else
 (if t<73 then
 (if t=72 then m9v 15 33 0x4002803101da097c1aa826b01720013ffc801d0126120cd7bc3af857247a402c7b66ba00d2ab6d3c1692029b1511551d17286e0dab35547df0595d96401e else 0) else
 (if t=73 then m9v 15 33 0x3fff7fe8ff15fb43f277eb4ff11ffc40007ff2fe59fa3c50aa66f544a2dd40127c9accb1202b724aa7f1599c9f1fe03b4319e2096376459d1034de664018 else 0))) else
 (if t<96 then
 (if t<75 then
 (if t=74 then m9v 13 23 0x3fc608b3d0d6fec0e5c100679a2858738d93dc1cb659920e90244ec615cbf1384c1cdd0500d else 0) else
 (if t=75 then m9v 12 22 0x866acaec6e609988007995362d28acf2c9f867d13a1469f289665f46a81277b806 else 0)) else
 (if t<97 then
 (if t=96 then m9v 19 33 0x3ff977f640fa25de3733b8657b4610071e03534013d7f9ccf80c5c97c38a4d8a83933b961e9d3ffd07c78ccae3d0a3c2ed4f98d9d0e6c1d15da3c863e9c90a23e063db8c6f5d862fed8de7dec0015 else 0) else
 (if t<98 then
 (if t=97 then m9v 17 33 0xffd67f04bd9b9d00ae02a760abf3e2029f00567f653cd4dab00db0c9ecd5b6c23a1cff4a794826bf03554914cbb554799da33020c202cb48e820ea8c5a03b12c09d1ce310093 else 0) else
 (if t=98 then m9v 16 33 0x7ffb7fc47edb7d207c2e7d9c7f96800c7ffe7fdb7e517b4083809f30a4c887d57f657c8c660046f86de4ac4688ef72ba3fd63b09931b82696db95449835177108069 else 0))))) else
 (if t<104 then
 (if t<101 then
 (if t<100 then
 (if t=99 then m9v 12 30 0x8018088168147fb7f88007ff7e275668a6686e47c481689491a90188467f84889c99acf87b87064c59f6652823 else 0) else
 (if t=100 then m9v 13 33 0xffd7ee3d3dc74d8571e3e0dffd0017f5bce199c8c135127f5dc501080b424e018b9348536b21e140ca38412dead09d890c3adf21000 else 0)) else
 (if t<102 then
 (if t=101 then m9v 13 33 0xffe7f43e29da2e56765be91ffb0027f93d9dbf6e799f2da924a502a7a0a93059e8e8aa044e5aac34b133c8f6046c8142b427dcf1000 else 0) else
 (if t<103 then
 (if t=102 then m9v 14 23 0x1fe2807a4b0ba9af7891660217b5171832319e8bae23c36cc89441f1e44783259ee4ab608a76f600a else 0) else
 (if t=103 then m9v 14 23 0x1fe8807a3eab07acb88de20107c298b64089b43b2123437040d522fea37c82e1b0a544605a78da00c else 0)))) else
 (if t<128 then
 (if t<105 then
 (if t=104 then m9v 13 23 0x3fda0231c1aacd64e2ff0057cab35d252e13acbc5d5c967e63a9464a0acdd859e4091e77006 else 0) else
 (if t=105 then m9v 10 22 0x86ebdf2fb09b200795442862af9a8c668350b6718ad95449fb78201 else 0)) else
 (if t<129 then
 (if t=128 then m9v 17 33 0xfff47fb8bf539f2bcf7887da53ffd2016900247fd33efa5e76d03229f8153f122900ff987c2f31818fb1cca42aa1845351c6087388312746a1a09ccd9e2525fc0891de2d004b else 0) else
 (if t<130 then
 (if t=129 then m9v 15 33 0x3ffd7fb8fd41f223dab7d00fefa00c40077fd4fbf1e8941d0a4b558f22a23fc47bd4c0e0e793364b2951571c0219442b8d2b320a834fe4af107d1d4a403c else 0) else
 (if t=130 then m9v 10 22 0x7a158190645c1f4862a8d02302e0fe9736cfe3b06e1e057ae858214 else 0)))))) else
 (if t<192 then
 (if t<160 then
 (if t<133 then
 (if t<132 then
 (if t=131 then m9v 11 22 0x1f03203c0841d8410841382d03a0260c8240650d60ec1db470a410fa01400 else 0) else
 (if t=132 then m9v 12 23 0x7f680094ac38c929688147a654e2065c6bde91268e1340c68e4832634438814760800 else 0)) else
 (if t<134 then
 (if t=133 then m9v 13 23 0x3fd20211fcb1059c239900c7c23151008d94b1846c1c086a42fc46020c0d8f55a4051e59004 else 0) else
 (if t<135 then
 (if t=134 then m9v 12 23 0x7fa8078f7affb268dc8047c363140f6ceb188d670635f3038c78316c955780b796803 else 0) else
 (if t=135 then m9v 8 22 0x849cc4c090807c644b84c898713c36888872607b7d80 else 0)))) else
 (if t<162 then
 (if t<161 then
 (if t=160 then m9v 14 23 0x1fe2802a424b54adfc8d49fe27ba17a43641a88bde23526de09e41f22672832199841aa118735a01e else 0) else
 (if t=161 then m9v 9 22 0x1ecba2b181b1008551b04f62629a51aae9569c50a80519b10a else 0)) else
 (if t<163 then
 (if t=162 then m9v 10 22 0x7d9ba5596a7da0a82a46a09ce3c9ce8a2c8b71747b23cad1ec89200 else 0) else
 (if t<164 then
 (if t=163 then m9v 11 23 0xff2024a0be9852504087b0b40b4320ba9251ae1041910c210344502fb1e8400 else 0) else
 (if t=164 then m9v 11 23 0xff602c86b336b23bc037c0c38fa366b3d1d5be9982d515e0db6255aff9e7c01 else 0))))) else
 (if t<512 then
 (if t<194 then
 (if t<193 then
 (if t=192 then 4 else 0) else
 (if t=193 then m9v 8 19 0x848c84808080705c90808c84248494c85f9c80 else 0)) else
 (if t<195 then
 (if t=194 then m9v 9 23 0x3fe052fc765659027aab49ac9c3cb9a6300ec0a16d050bd1f100 else 0) else
 (if t<224 then
 (if t=195 then m9v 4 12 0x7688ac776a78 else 0) else
 (if t=224 then m9v 6 22 0x867c719e17d94dda6d712300964c90ae0 else 0)))) else
 (if t<514 then
 (if t<513 then
 (if t=512 then m9v 21 33 0xffaab7e0b83b6af5aab00d0030780084310e211c61015547eb0db9d5b95021c71034503083dc7420e7c5010747bfa931c250e90bc7b9686e2343fa501e71e0c475857195393f01fc5b4f5faf736ce3e20d5f94a6ff99a else 0) else
 (if t=513 then m9v 20 33 0x7fbbc7cd1e70a045a0264ef20637947dde08310e80a907e0106cbdc39bb40b9c031d42792ec847188069a78d704bd2800254104b470c408177671f723cd102b8d0729ce7fb6e72d5c611987c13c7b8667fe2c else 0)) else
 (if t<515 then
 (if t=514 then m9v 20 33 0x7fe2c7ea1c7955c6f47c69b3671c187d5a680924802be7f28b77c60623125146c67b11860f08362e7ffd07c26e63a343c54e4dc3c85cee832d07689852e144ae287eb54809c675f0468de07edc47c5c580078 else 0) else
 (if t<516 then
 (if t=515 then m9v 18 33 0x1ffb87f285ef9875c69ca7c77d8dfa007fd09ff647f791ea346dc99befb98486aba989711fd107a90d5d9e253455f38b255e30056d6089d8c1ecae38f983219a5664c08201ca7717e00fc else 0) else
 (if t=516 then m9v 17 33 0x10010806040ed213710ea28646413a9fe58ff0c803640de2211138c8b821580d21e0efd347d5b35fb15f8d0b8cbd4146269ccc484ac3f9fcb4820f4adca8561141229e03b00a8 else 0)))))))) else
 (if t<672 then
 (if t<576 then
 (if t<545 then
 (if t<521 then
 (if t<519 then
 (if t<518 then
 (if t=517 then m9v 15 33 0x3fdc7ca0ded156322ac5810ed51fe7bfb87e08da48e9603d0265cdcb1e5a3e897a28aba05f416318d9104f9d91260c3da124160c239b45a2906d1dc24038 else 0) else
 (if t=518 then m9v 16 33 0x7fbb7cc47019573246d35708745d7fbe802d7e1d6e0c3c6d022c0b015022783d7fc67c2f64bc362d27085699780a7e6c75ee6b56782e7e7f801d7c9a80617e908000 else 0)) else
 (if t<520 then
 (if t=519 then m9v 16 33 0x7fd67e08765267255d0e66a778747fc1802a7eda74f456d236e944486f2f7f8280617ca36764411541fc6f837cb17ac765ea5ed57f047f0b7a887207816c7cd48000 else 0) else
 (if t=520 then m9v 15 25 0x3ffa8000ff1200a4848b54971c2420c06c7ba0bd20d9033a8b46914e9b821530264f2d02073b3f449950a49d53c014 else 0))) else
 (if t<523 then
 (if t<522 then
 (if t=521 then m9v 15 33 0x400c81210b1238d49fc8e7d08a2006bfe880a90b8a6055fd2e67da382524403b7c74c90124b43dfced92231b24120e228536f60e232ba45190919d4b401e else 0) else
 (if t=522 then m9v 15 33 0x3fff7fe8ff15fb33f177e58fe35fef3ff97ff2fe61fb8c5e4a9e159da309c0127c66ca01176b7b0ae031689c6a1e0a38411e2a098b6d157350495e3ac018 else 0)) else
 (if t<524 then
 (if t=523 then m9v 14 33 0x1ffa7ee1e9e71c5af270d1eb87f8e0067f59e6469d58e8812a61987ea0037b917ea375164e9d2e1ef72c10693cfa2c58195c075cca08979fe00d else 0) else
 (if t<544 then
 (if t=524 then m9v 13 33 0x100381242c639128c8fc430204100080ac31a6316d0c4e56422610007f93ea20c5468afa4461e6cc946b84a02088edb6ca41d5f0b006 else 0) else
 (if t=544 then m9v 20 33 0x7fe2c7ea5e798f8708986d4307733c81c08823f4806187f1fc778b961bda510e667ddc86e3784bc0803da7c47e64c823e6d24bb3c8079882a4e7774a56c364cbce7ac6c8035476f166a31a7db767c87a7fe47 else 0))))) else
 (if t<550 then
 (if t<547 then
 (if t<546 then
 (if t=545 then m9v 19 33 0x3fef27e6c8f0b1db3bc337b470bf0fc25e04d4402507f058ecc75757b25a4c68eaf19c821786400757b210b7ee0a904a11f48b3550a495cd9b21cba388acfe89e03fc390f25f82efd055eae0c0015 else 0) else
 (if t=546 then m9v 18 33 0x1ffb87f285ef8e75ab1c8c477261f924803ea00407f7b9eb206dd4da69684daa5f50864f1fee17c0f58a8f3cc9d6db69b2d21cc3739a513113d8b61d1581c89c4ab5d936007b7a0d60093 else 0)) else
 (if t<548 then
 (if t=547 then m9v 16 33 0x8001800c803e80bc817881d881027fc07fbb80047fd18152917cb220b0fc889e7ecf7c5e64a846727880bd868c5b70a2361e31f497c183a86b144e7d82f676628069 else 0) else
 (if t<549 then
 (if t=548 then m9v 13 33 0xffa7dc3a798f2b32673bdc1fdcfe07eb39ad47269353cc119dc8f657b3ae98b62a81b2240cdd5087f3cfdaba0f6d4d40546a5b4d023 else 0) else
 (if t=549 then m9v 15 33 0x3fed7e38ee7da6230456984f35dff8400a7ef6ec396a09c723b52c39deb8bff27e26e5716a0a7446480f3160083f5f79c8fa79fa5c03b7ea702bdfa3c000 else 0)))) else
 (if t<552 then
 (if t<551 then
 (if t=550 then m9v 14 33 0x1ff47dc1d3c63996046309dd87fba00c7eb1cce50c8c2249f9f24847202f7ae968c2238c0479d1fbd74e126a407a1117f39cae60a60c27942000 else 0) else
 (if t=551 then m9v 14 25 0x1fff8001fe2805246ab7f2ed890f202b7b7975e34399deb79a32d6d689ee22ca4fb82719f34a160ee761a00a else 0)) else
 (if t<553 then
 (if t=552 then m9v 14 33 0x2002806207684be1aa84d605c8009ffc803a06d88567a3beeee598f120137c8d9684855de7b8023557038d4f31ae47082d5ad952620a1781200c else 0) else
 (if t<554 then
 (if t=553 then m9v 13 33 0xfff7fa3f15ed0f277ad3f11ff10007fcbed1e3b0069e353b22c90047c2b1a1024ce8a89c549c7879e37ec64a090dca58c40dde5b006 else 0) else
 (if t=554 then m9v 9 22 0x21b5aec722610079a9cc328f64c19a1f1bd9a18c13cc4dcf01 else 0)))))) else
 (if t<609 then
 (if t<580 then
 (if t<578 then
 (if t<577 then
 (if t=576 then m9v 18 33 0x1ff977ec81e89771b99b865768c201c781a9a013d7f399e11264d6d701c7f196718e898ce003c7ad5565b42597d1af4995ee21b470940d5ce2856a0c8881b45b677541f1fa0f787b1ffde else 0) else
 (if t=577 then m9v 17 33 0xffd67f04bd9b9d00ae02a760abf3e2029f00567f653ced9aa96cce18851cfba223e4ff9b7b20adc70b096a35ea1d844a81c1d86ab12b4fc483208d2da31537d4016de09d004b else 0)) else
 (if t<579 then
 (if t=578 then m9v 15 33 0x3ffb7f88fb6de903c2e7b38fe5a0063ffe7fb6f9b1d93bf58a4755e1227bbf927b30b7d0c203224b9851831b8a1504230b2e0a0d3b419476906c5d37403c else 0) else
 (if t=579 then m9v 11 30 0x200c0882d051fdbf8800ffdfec138b10c1be3cf7f6f5ddacdac08e65efafb6c7caa003252dd40d7ec14 else 0))) else
 (if t<582 then
 (if t<581 then
 (if t=580 then m9v 12 33 0x7fd7dc74f63a58563c7837fe8017eb7384f31c41174427558047f179062b3e44076d085c97695c7f87af84185c8677c5800 else 0) else
 (if t=581 then m9v 12 33 0x7fe7e878a6d16566cb7a47fd8027f2771605575857ab29128157914b804732ca1688a6a016d0cf8ee80f643425845740800 else 0)) else
 (if t<583 then
 (if t=582 then m9v 13 23 0x3fd20191e0aee58c237d00e7c431c1070d90af045f1c286e8329c6fa09ed9255440e9e2f004 else 0) else
 (if t<608 then
 (if t=583 then m9v 12 23 0x7fa8078f7affb268dc8047c363140f6d0b188ce70635d3078dd82d6c554981778e803 else 0) else
 (if t=608 then m9v 16 33 0x7ff47f717d4e795e77887b4a7ff480b480247fa67c3473aa79279eacadb88c387fcb7b0e5a962b02588eafa08c4d6e2e29ae1e2e8dd982dc690a490280a475f4801e else 0))))) else
 (if t<614 then
 (if t<611 then
 (if t<610 then
 (if t=609 then m9v 14 33 0x1ffd7f71f507911dab7a01fbe80620077fa9f107419ee9a49ecae8c45fdc7aa95ef25dd6d9ba2e33d6c7c86318225cd8339979414a0e9739201e else 0) else
 (if t=610 then m9v 9 22 0x1f0c83a9ad78f7844e2dd2e5f25e3b67d47b5cade42db95b0a else 0)) else
 (if t<612 then
 (if t=611 then m9v 10 22 0x7c99e449277760783a62ad9d63159e8e303cb5dd782319fa1a80a00 else 0) else
 (if t<613 then
 (if t=612 then m9v 11 23 0xff200484b61752484087b8bb0ce31cb191b5b61482391760a3484f7021e0400 else 0) else
 (if t=613 then m9v 11 23 0xff60247fb1167239c037c2c5500b65b191b1c09a92fd1820c36455b015e5c01 else 0)))) else
 (if t<641 then
 (if t<640 then
 (if t=614 then m9v 6 22 0x7d93d0720867b5e39c932c597e5adf8a0 else 0) else
 (if t=640 then m9v 13 23 0x3fc200922cb825d82380ff07b62e50c78d10c144731b3444c18d4cf20dcca43e841f1cb900c else 0)) else
 (if t<642 then
 (if t=641 then m9v 8 22 0x7c643c407080849cb47c385c90c4d4a47484809c7084 else 0) else
 (if t<643 then
 (if t=642 then m9v 8 22 0x7c643c447c84849cb46c146c90d0d8487898c8788f80 else 0) else
 (if t=643 then m9v 9 23 0x3fe0328bee1651027b2d0b4c8bac95ae411943210d1503ede900 else 0))))))) else
 (if t<1088 then
 (if t<1031 then
 (if t<1026 then
 (if t<1024 then
 (if t<673 then
 (if t=672 then 1 else 0) else
 (if t=673 then m9v 6 19 0x218e182081c5e4823849865c989e0 else 0)) else
 (if t<1025 then
 (if t=1024 then m9v 19 33 0x3fe2c7d4bce63e1844c2d4306e6790702211fa406187e3f8de8e90f108ef994089afa6a2154a4044879fdaa95fc59449127670b51021f5d3cb258533bcaae4a0dfdf2baefb679dcf7d25f1c63fe89 else 0) else
 (if t=1025 then m9v 19 33 0x3fef27e6c8f0b1db3bc337b470bf0fc25e04d4402507f058ecff9759423ee05da55021ea0c37400fc7c190c6c60eaca23e187eb7d042a9ddceab8d24e5a8f7c920106bbb226bf84fce11f3b73ffde else 0))) else
 (if t<1028 then
 (if t<1027 then
 (if t=1026 then m9v 17 33 0xffb87e50bbe39ad58c8c46e4c3e49201f500407ef73ae0d6de0973071d64ba121c88ff567a0e29fa865807e5a9adc44091bd186072253042bea07a8d9f0542ebfb09e2dd004b else 0) else
 (if t=1027 then m9v 15 33 0x4001801900fa05e417883b10409fe03fbb8008ffb208b4c60c5d587922db3f187b1ab640cb13bd4d53922f1aca0e0c16593cc214732283f0105d9cfc403c else 0)) else
 (if t<1029 then
 (if t=1028 then m9v 13 33 0xffa7dc3a798f2b32673bdc1fdcfe07eb39ad48a6e75a5c4f1ef8f7e7adad48a129f1b104439cfc819351cfe6132dd54e5c285d21014 else 0) else
 (if t<1030 then
 (if t=1029 then m9v 15 33 0x3fed7e38ee7da6230456984f35dff8400a7ef6ec396b49d8a40a2cd89f013fe87dd6e11159ca7806a7af8a1fb83ca8732ef669fd53ffa7dfcffc5fd84000 else 0) else
 (if t=1030 then m9v 14 33 0x1ff47dc1d3c63996046309dd87fba00c7eb1cd85118b643e69bd280120167c018b23610e526ff9f8079697e256d1f407f61e6670320227d02000 else 0))))) else
 (if t<1058 then
 (if t<1033 then
 (if t<1032 then
 (if t=1031 then m9v 13 25 0xfff8003fd20111c4acc57c236d0147c632310d8d8cac2c4e1c4872c35b4842078d9354a4191e01004 else 0) else
 (if t=1032 then m9v 12 33 0x80281887692f9aa93585c8027fc80e87f9fecb0e9ccc89288067dc6e360296dc948fb70436036c98c8366a04fb83a774803 else 0)) else
 (if t<1056 then
 (if t=1033 then m9v 10 33 0x1ff7d1c55a127569c47e2007e5be43c5a2858c7d2007b57c2fccc6a5fa79d8e5c5e27fdf0771fc7f200 else 0) else
 (if t<1057 then
 (if t=1056 then m9v 18 33 0x1ff977ec81e89771b99b865768c201c781a9a013d7f399e1bd64f1d5d206f03e2cee8554e008d7c3d5910c3de2d3e40879ae100576779483448b79f95f80aadd5af66c7df9c77bd69ffc9 else 0) else
 (if t=1057 then m9v 16 33 0x7fd67e09766e6805602a6c157cf8814f80567eca7401552742456eed9be889ba7fdc79094c4d06b731069d7089b36c7e226f13e78583822f69914b717f237714801e else 0)))) else
 (if t<1060 then
 (if t<1059 then
 (if t=1058 then m9v 14 33 0x1ffb7f11edb7481c2e7671f968031ffe7f6de806c35c10a09ed4e8b49fb8799940c1599522c27a3ae69b85420b4660c84098e13cda0ad736a01e else 0) else
 (if t=1059 then m9v 11 30 0x200c0882d051fdbf8800ffe04c67a4f421ec3da7dee0d89ca4ced0bdd92594cf77610b534351b5b940a else 0)) else
 (if t<1061 then
 (if t=1060 then m9v 12 33 0x7fd7dc74f63a58563c7837fe8017eb73850925e28d59c79b7fd7db6f650d4125c97818047ee7887b97e380d7f18177e7800 else 0) else
 (if t<1062 then
 (if t=1061 then m9v 12 33 0x7fe7e878a6d16566cb7a47fd8027f277760b4d96358548528087c162c38f48883082476651b4a781f80375167280f7b8800 else 0) else
 (if t=1062 then m9v 11 23 0xff601c78aef632384047c4c7107364aed171c29ba32f1d209b64551041e2c01 else 0)))))) else
 (if t<1538 then
 (if t<1120 then
 (if t<1090 then
 (if t<1089 then
 (if t=1088 then m9v 15 33 0x3ff47ee2f539caf37887694ffd205a40247f4cf1a99d4b22e8fdb56f63343ff079eca4c05ad22f5abdb18e1b0e902b11f5158e0b333bd454aff55d614006 else 0) else
 (if t=1089 then m9v 13 33 0xffd7ee3d41c88dab7403efa0310077f53c799f8cd694f57b2310fee79927e849893cb7246b1aa63160cb49f20d6c973ed4131ce900c else 0)) else
 (if t<1091 then
 (if t=1090 then m9v 8 20 0x7e72687a808084a4b4697e6a80f07c642da85c84 else 0) else
 (if t<1092 then
 (if t=1091 then m9v 8 22 0x7c643c427682849cb474266490cad676778ea4878180 else 0) else
 (if t=1092 then m9v 9 23 0x3fe0121b65d649027baeccec7b1c6db65223c620ad24f409e100 else 0)))) else
 (if t<1122 then
 (if t<1121 then
 (if t=1120 then m9v 12 23 0x7f98018eeb05b2e8c17f97c06163c46b4b848cd6f62ee25e94d83269047d82874f803 else 0) else
 (if t=1121 then m9v 6 22 0x7d93d0720867b5f397931d69761827721 else 0)) else
 (if t<1536 then
 (if t=1122 then m9v 6 22 0x7d93d17e1867b5b15b934d927a6c9e920 else 0) else
 (if t<1537 then
 (if t=1536 then m9v 17 33 0xff977d903a25d8dccb8656d184071e0d4d013d7e73388e12866505447fcbf71a139700c67a72abdd0780e58447711c0f99d4ce98923f493b639ffbeeb7f67b13e8ddf158ffcc else 0) else
 (if t=1537 then m9v 16 33 0x7fd67e09766e6805602a6c157cf8814f80567eca743755113ac0570183298406800f7b065b7327e03acc8243835174c94a513fe07d298096747565377e937bc68006 else 0))))) else
 (if t<1569 then
 (if t<1540 then
 (if t<1539 then
 (if t=1538 then m9v 14 33 0x1ffb7f11edb7481c2e7671f968031ffe7f6de8e6bcd98e82725c4853dfd87bf98863bd970c9dba1ce73a51363e5225681edc4d5d9202179f600c else 0) else
 (if t=1539 then m9v 11 30 0x200c0882d051fdbf8800ffe04c67a55482023e57dee0d86c62c21171daa834cf3da1238d59307ddec04 else 0)) else
 (if t<1541 then
 (if t=1540 then m9v 12 33 0x7fd7dc74f63a58563c7837fe8017eb7385132a433763a7bd7fa7d16b048b42468f7d67dc73e6b478a7fa7f97ce7ef7fb800 else 0) else
 (if t<1568 then
 (if t=1541 then m9v 11 33 0x3fe7d0e2968a56596e91fec027e4de90708b248c95f94017b2b989993667afd1e4af2526ec9febd8738fd1fa400 else 0) else
 (if t=1568 then m9v 14 33 0x1ff47dc5d4e65797886d29ff482d20247e99c8e4ebcdb864f663c8ab200978d52bf02549fe957a23d6d4096514e605181c5ab14d55f857761ffd else 0)))) else
 (if t<1600 then
 (if t<1570 then
 (if t=1569 then m9v 12 33 0x7fd7dc7506445ab6807be8188077ea7274f437665398488e7fb78b49e00a2ba9d78996c521412c87f8256954a5800769803 else 0) else
 (if t=1570 then m9v 7 22 0x214ec365e3d7cc9454fd19b932d9e1b02d21ac1 else 0)) else
 (if t<2048 then
 (if t=1600 then m9v 10 23 0x1fe80242b62e48d9fe7b976339a0bf23c6d4921965483d9a41a0674200 else 0) else
 (if t<2049 then
 (if t=2048 then m9v 14 33 0x1ff47dc5d4e65797886d29ff482d20247e99ca34ee0b464451d9e82820187ba982e32c8e3070ea00479197c255c9dd07fa9e9c72fdf827e39ffd else 0) else
 (if t=2049 then m9v 12 33 0x7fd7dc7506445ab6807be8188077ea72c4ee2a83da7048088047be62034a3806e67f479a61458677c7fa7b07487e87e8800 else 0)))))))))
theorem dFx:Has 17 5:=
 m9x (p:=naO) (by decide+kernel)
end aaa.adI.c2Q.dFm
end
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.adI.bF4
open c2Q
theorem df6:dcu 9 3:=by
 refine dFB (u:=9) ?_
 intro z hz
 have hl:z≤2:=by omega
 interval_cases z
 · exact dFm.dFy
 · exact dFm.dFz
 · exact dFm.dFA
theorem diH:dcu 10 4:=by
 refine dFB (u:=10) ?_
 intro z hz
 have hl:z≤3:=by omega
 interval_cases z
 · exact dFm.dFo
 · exact dFm.dFp
 · exact dFm.dFq
 · exact dFm.dFr
theorem dFn:dcu 17 6:=by
 refine dFB (u:=17) ?_
 intro z hz
 have hl:z≤5:=by omega
 interval_cases z
 · exact dFm.dFs
 · exact dFm.dFt
 · exact dFm.dFu
 · exact dFm.dFv
 · exact dFm.dFw
 · exact dFm.dFx
end aaa.adI.bF4
end
