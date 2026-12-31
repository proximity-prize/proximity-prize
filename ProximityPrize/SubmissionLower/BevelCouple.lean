import ProximityPrize.SubmissionLower.BevelLedger
import ProximityPrize.SubmissionLower.BevelInterpolation
import ProximityPrize.SubmissionLower.CroppedPages
import ProximityPrize.SubmissionLower.HingeCrest
import ProximityPrize.SubmissionLower.PairShift
import ProximityPrize.SubmissionLower.BevelSpan
set_option Elab.async false
set_option linter.all false
section
set_option linter.unusedSectionVars false
section FastHinge
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Hinge
open Finset Contact
variable{a w k p m b u t r j δ:ℕ}
structure HingeSide where
 a:ℕ
 w:ℕ
 n:ℕ
 aSub:ℕ
 C2:ℕ
 C1:ℕ
 C0:ℕ
 D2:ℕ
 D1:ℕ
 D0:ℕ

def makeSide(a w k p:ℕ):HingeSide:=
 let K:=k+1
 let n:=w-3*K
 let t:=Biv.momentN 0 n
 let m1:=Biv.momentN 1 n
 match Nat.ble (2*(p+1)) w with
 | true=>
  let r:=w-2*(p+1)
  let aa:=(r+2)*(r+4)
  let u:=w%2
  let P2:=aa*(40*r+60)
  let P1:=aa*(10*r*r+60*r+60)+u*60*w
  let P0:=aa*(28*r*r*r+97*r*r+20*r*w*w+54*r+30*w*w)
  let N2:=u*60
  let N1:=aa*(40*r*w+60*w)+u*30
  let N0:=aa*(30*r*r*w+60*r*w)+u*15*(2*w*w+6*w+3)
  ⟨a,w,n,a-K,N2,960*K*t+N1,960*K*m1+N0,P2,P1,960*K*((K+n)*t)+P0⟩
 | false=>
  ⟨a,w,n,a-K,0,960*K*t,960*K*m1,0,0,960*K*((K+n)*t)⟩

def evalSide(s:HingeSide)(m:ℕ):ℕ×ℕ:=
 match s with
 | ⟨a,w,n,aSub,C2,C1,C0,D2,D1,D0⟩=>
  (960*Biv.costFast a w m+(C2*m+C1)*m+C0,
   960*Biv.costFast aSub n m+(D2*m+D1)*m+D0)

theorem evalSide_value(hp:2*p≤w)(m:ℕ):
  ((evalSide (makeSide a w k p) m).1:ℤ)-(evalSide (makeSide a w k p) m).2 =
  80*value a w k p m:=by
 have h80:80*rebate w p m=residualFee w p m:=by
  have h:80*refund w p m=atEnd w p (antiderivative w m):=by
   exact boundary (fun P R=>stepPoly m P R) _ _ (by
    intro P R he
    rw[he]
    push_cast
    unfold stepPoly antiderivative
    ring) hp
  rw[←rebate_eq hp, ←residualFee_eq hp] at h
  exact h
 have hdiff:
   ((evalSide (makeSide a w k p) m).1:ℤ)-(evalSide (makeSide a w k p) m).2 =
   960*Trim.price a w k m-residualFee w p m:=by
  unfold evalSide makeSide Trim.price residualFee
  dsimp only
  by_cases h:2*(p+1)≤w
  · rw[Nat.ble_eq.mpr h,if_pos h]
    dsimp only
    push_cast
    ring
  · have hf:Nat.ble (2*(p+1)) w=false:=by
     cases hq:Nat.ble (2*(p+1)) w
     · rfl
     · exact absurd (Nat.ble_eq.mp hq) h
    rw[hf,if_neg h]
    dsimp only
    push_cast
    ring
 unfold value
 omega


def paySide(a w k p m a' w' k' p' m' fee δ:ℕ):Bool:=
 let f:=evalSide (makeSide a w k p) m
 let g:=evalSide (makeSide a' w' k' p') m'
 Nat.ble (Nat.mul 2 p) w && Nat.ble (Nat.mul 2 p') w' &&
  Nat.ble (Nat.add (Nat.add f.1 g.2) (Nat.mul 960 fee))
   (Nat.add (Nat.add f.2 g.1) (Nat.mul 960 δ))

theorem paySide_sound{a' w' k' p' m' fee:ℕ}
  (h:paySide a w k p m a' w' k' p' m' fee δ=true):
  value a w k p m+12*(fee:ℤ)≤12*(δ:ℤ)+value a' w' k' p' m':=by
 have ad (x y:ℕ):Nat.add x y=x+y:=rfl
 have mu (x y:ℕ):Nat.mul x y=x*y:=rfl
 simp only[paySide,Bool.and_eq_true,Nat.ble_eq,ad,mu] at h
 have h₁:=evalSide_value (a:=a) (k:=k) h.1.1 m
 have h₂:=evalSide_value (a:=a') (k:=k') h.1.2 m'
 omega

def approvedN(a w k p b r m δ j:ℕ):Bool:=
 allowed a w k p m && allowed (a-b) (w-6) (k-2) (p-r) (m-j) &&
  decide (b≤a∧j≤m∧2≤k∧3≤p∧2*(p+1)≤w∧(r=2∨r=3)) &&
  paySide a w k p m (a-b) (w-6) (k-2) (p-r) (m-j) (penalty a w k m b j+budgetTail a w p m b r j) δ

theorem approvedN_sound(h:approvedN a w k p b r m δ j=true):
  approved a w k p b r m δ j=true:=by
 simp only[approvedN,Bool.and_eq_true,decide_eq_true_eq] at h
 simp only[approved,Bool.and_eq_true,decide_eq_true_eq]
 exact⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2.1,h.1.2.2.2.2.1,
  h.1.2.2.2.2.2.1,h.1.2.2.2.2.2.2,paySide_sound h.2⟩

def pairApprovedN(a w k p b u t r m δ j:ℕ):Bool:=
 allowed a w k p m && allowed (a-b) (w-u) (k-t) (p-r) (m-j) &&
  decide (b≤a∧j≤m∧w-u-3*(k-t+1)≤w-3*(k+1)∧3≤p∧2*(p+1)+1≤w ∧
   (u=6∨u=7∧w%2=1)∧(r=2∨r=3)) &&
  paySide a w k p m (a-b) (w-u) (k-t) (p-r) (m-j) (pairFee a w k m b u t j+budgetPair a w p m b u r j) δ

theorem pairApprovedN_sound(h:pairApprovedN a w k p b u t r m δ j=true):
  pairApproved a w k p b u t r m δ j=true:=by
 simp only[pairApprovedN,Bool.and_eq_true,decide_eq_true_eq] at h
 simp only[pairApproved,Bool.and_eq_true,decide_eq_true_eq]
 obtain⟨⟨ha,hb,hj,hk,hp,hw,hu,hr⟩,hf⟩:=h
 exact⟨ha,hb,hj,hk,hp,hw,hu,hr,paySide_sound hf⟩

end Aster71.Hinge
end
end FastHinge

section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable{L₀ L₁ t₀ δ Y₀ Y₁ X₀:ℕ}

def modelTest(a w z p:ℕ):Bool:=
 if w≤z then decide (w≤a∧w≤2*p+1)
 else fitsTest a w z && decide (w≤2*p+1∨(2*p≤w∧(3*z≤w∧z+2≤p∧2*w≤5*p+4)∧w≤2*p+z))

theorem modelTest_sound(hh:modelTest a w z p=true):Model a w z p:=by
 unfold modelTest at hh
 split at hh
 next h=>
  rw[decide_eq_true_eq] at hh
  exact .plain hh.1 hh.2 h
 rw[Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨h,hp|⟨h₁,h₂,h₃⟩⟩:=hh
 · exact .cropped hp (fits_sound h)
 exact .both h₁ h₂ h₃ (fits_sound h)

def hotTest(a w z p m:ℕ):=
 if w≤z then decide (w≤a∧w≤2*p+1) && hot a w m
 else decide (m≤a+2*w∧(w≤2*p+1∨(2*p≤w∧(3*z≤w∧z+2≤p∧2*w≤5*p+4)∧w≤2*p+z))) &&
  hotC a w z

theorem hotTest_sound(hh:hotTest a w z p m=true):
  ∃n,m≤n∧DoubleCut.BalancedC a w z p n:=by
 unfold hotTest at hh
 split at hh
 next hz=>
  rw[Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain⟨n,hm,hb⟩:=hot_sound hh.1.1 hh.2
  exact⟨n,hm,full_balance hh.1.2 hz hb⟩
 rw[Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨hm,hp⟩,hc⟩:=hh
 have h:=hotC_sound hc
 refine⟨_,hm,?_⟩
 rcases hp with hp|⟨h₁,h₂,h₃⟩
 · exact crop_balance hp h
 simp only[hotC,decide_eq_true_eq] at hc
 refine⟨le_rfl,?_⟩
 rw[DoubleCut.amount,←Hinge.bill_eq (by omega)]
 exact Hinge.balanced hc.1 le_rfl h₂ h₁ h₃ h.2

def bulkTest(b u a w z p t₀ r₀ m j δ:ℕ):Bool:=
 if w≤z then
  decide (w≤a∧w-u≤a-b∧w≤2*p+1∧w-u≤2*(p-r₀)+1∧w-u≤z-t₀ ∧
   costFast a w m≤δ+costFast (a-b) (w-u) (m-j))
 else if w≤2*p+1 then
  decide (w-u≤2*(p-r₀)+1) && Trim.testStepAt t₀ a w z b u m 0 δ j
 else if t₀=2∧u=6 then
  decide (t₀=2∧u=6∧3*z≤w∧3*(z-2)≤w-6) && Hinge.approvedN a w z p b r₀ m δ j
 else decide (3*z≤w∧3*(z-t₀)≤w-u) && Hinge.pairApprovedN a w z p b u t₀ r₀ m δ j

theorem bulkTest_sound(hh:bulkTest b u a w z p t₀ r₀ m j δ=true):
  bulk a w z p m≤δ+bulk (a-b) (w-u) (z-t₀) (p-r₀) (m-j):=by
 unfold bulkTest at hh
 split at hh
 next hz=>
  rw[decide_eq_true_eq] at hh
  obtain⟨ha,ht,hp,hq,hk,he⟩:=hh
  rw[full_bulk hp hz,full_bulk hq hk,cost_fast ha,cost_fast ht]
  exact he
 split at hh
 next hp=>
  rw[Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain⟨hr,hh⟩:=hh
  rw[wide_bulk hp,wide_bulk hr]
  simpa only[zero_mul,Nat.sub_zero,zero_add,one_mul] using Trim.checked_stepAt hh
 split at hh
 · rw[Bool.and_eq_true,decide_eq_true_eq] at hh
   obtain⟨⟨rfl,rfl,hz,hk⟩,hh⟩:=hh
   rw[bulk,bulk,←Hinge.bill_eq hz,←Hinge.bill_eq hk]
   exact Hinge.approved_le (Hinge.approvedN_sound hh)
 rw[Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨hz,hk⟩,hh⟩:=hh
 rw[bulk,bulk,←Hinge.bill_eq hz,←Hinge.bill_eq hk]
 exact Hinge.pairApproved_le (Hinge.pairApprovedN_sound hh)

end Aster71.Bevel
end
end
end
set_option autoImplicit false

section BevelCouple
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)





variable{Y₀ Y₁ X₀ X₁:ℕ}


theorem delta_change{x y d:ℕ}(h:x≤y+d):
  delta34 x≤delta34 y+((d+2)/3+1):=by
 unfold delta34
 by_cases h₁:y≤x
 · omega
 omega

def extra(Y₀ X₀ d:ℕ):=
 ((X₀/2+1)*(X₀/2+2)/2)*((X₀+1)*(Y₀/2+1))*((d+2)/3+1)

/-- Compare the capped tails pointwise on the residual board. Only the entries
stamped by a point in the small triangle can contribute to the error. -/
theorem compare_delta{a' w' z' m':ℕ}(hc:Y₁≤Y₀)(hz:Y₀≤2*z)
  (h₁:m'+w'+a+4*z≤ m+w+a'+4*z'+d)(h₂:m'+w'+Y₁≤a'+4*z'+X₀):
  surplus a' w' z' Y₁ m'≤ surplus a w z Y₀ m+extra Y₀ X₀ d:=by
 let S:=activeCorner a' w' z' Y₁ m'
 have hm:S⊆pocket Y₀:=(filter_subset ..).trans (pocket_mono hc)
 have ha:surplus a' w' z' Y₁ m'= ∑v∈S,delta34 (corner a' w' z' m' v):=by
  refine(sum_subset (filter_subset ..) ?_).symm
  intro v hv hn
  have hn':corner a' w' z' m' v=0:=
   Nat.eq_zero_of_not_pos fun ht=>hn (mem_filter.mpr ⟨hv,ht⟩)
  rw[hn']
  decide
 rw[ha]
 have hd (v:Quad) (hv:v∈S):corner a' w' z' m' v≤corner a w z m v+d:=by
  rcases v with ⟨i,j,t,r⟩
  have:=mem_pocket.mp (hm hv)
  simp only[corner,height]
  omega
 have he:=sum_le_sum (fun v hv=>delta_change (hd v hv))
 rw[sum_add_distrib,sum_const,smul_eq_mul] at he
 refine he.trans (Nat.add_le_add (sum_le_sum_of_subset hm) (Nat.mul_le_mul_right _ ?_))
 have ht:=active_bound h₂
 exact ht.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))

theorem compare_bill{a' w' z' m' p':ℕ}(hc:Y₁≤Y₀)
  (h:Fits a w z p Y₀ m)(h':Fits a' w' z' p' Y₁ m')
  (h₁:m'+w'+a+4*z≤ m+w+a'+4*z'+d)(h₂:m'+w'+Y₁≤a'+4*z'+X₀)
  (hr:(∑x∈Hinge.pool a w z p,Hinge.charge w z p m x)+baseLine a' w' Y₁ m' +
     extra Y₀ X₀ d ≤
   (∑x∈Hinge.pool a' w' z' p',Hinge.charge w' z' p' m' x)+baseLine a w Y₀ m+r):
  bill a w z p (a+w-Y₀) m≤bill a' w' z' p' (a'+w'-Y₁) m'+r:=by
 have ht:=compare_delta hc h.third h₁ h₂
 rw[charge_sum h,charge_sum h',split_gain,split_gain] at hr
 omega

end Aster71.Bevel
end
end
end BevelCouple

section BevelBill
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable{L₀ L₁ t₀ δ Y₀ Y₁ X₀:ℕ}

theorem bill_full(h:a+w≤L₀)(z p m:ℕ):
  bill a w z p L₀ m=bulk a w z p m:=by
 have ht:tiles a w z p L₀=Hinge.pool a w z p:=by
  ext x
  rw[tile,Hinge.inside,ord_eq]
  omega
 rw[bill,ht,bulk]
 symm
 refine sum_congr rfl fun x hx=> ?_
 obtain⟨ha,hw,_⟩:=Hinge.inside.mp hx
 have hh:=deg_eq x
 rw[ord_eq] at hw
 by_cases ho:offset L₀ x.degree=0
 · simp only[charge,Hinge.charge,ho,Nat.sub_zero]
 unfold offset at ho
 let t:=offset L₀ x.degree
 let v:=w-(x 1+2*x 2+3*x 3)
 have hv:v≤x 0-t:=by unfold v t offset;omega
 rw[Hinge.charge,charge]
 dsimp only[Tickets.Joint.fee,Tickets.Joint.saved]
 rw[gain_tall (show v≤x 0 by omega),gain_tall hv]
 generalize Tickets.pairedGain v (x 1) (x 2) v (z-x 3) (p-(x 2+x 3))=g
 have ha':t≤x 0:=by unfold t offset;omega
 change m-(x 0+_)=m-t-(x 0-t+_)
 omega


-- [ag1 esp_fastline_nat: checksFit]
def checksFit(a w z p Y₀ m:ℕ):=
 Nat.ble (Nat.mul 2 w) a && Nat.ble (Nat.mul 2 Y₀) w &&
 Nat.ble Y₀ (Nat.mul 2 z) && Nat.ble Y₀ p &&
 Nat.ble (Nat.add m Y₀) a &&
 Nat.ble (Nat.add (Nat.add m w) (Nat.mul 3 Y₀)) (Nat.add a (Nat.mul 4 p)) &&
 Nat.ble (Nat.add (Nat.add m w) Y₀) (Nat.add a (Nat.mul 2 (Nat.add z p)))

theorem fit_sound(h:checksFit a w z p Y₀ m=true):Fits a w z p Y₀ m:=by
 unfold checksFit at h
 simp only[Bool.and_eq_true,Nat.ble_eq] at h
 obtain⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩:=h
 exact⟨⟨h₁,h₂,h₃,h₄⟩,h₅,h₆,h₇⟩

theorem Fits.lower(h:Fits a w z p Y₀ m)(hn:n≤ m):
  Fits a w z p Y₀ n:=by
 have h₁:=h.first
 have h₂:=h.second
 have h₃:=h.last
 exact⟨h.toFit,by omega,by omega,by omega⟩

def shock(a w z Y₀ m a' w' z' Y₁ m':ℕ):=
 extra Y₀ (m'+w'+Y₁-(a'+4*z')) (m'+w'+a+4*z-(m+w+a'+4*z'))

def rebateTest(b u a w z p t₀ r₀ Y₀ Y₁ m j δ:ℕ):=
 let out:=fastLine (a-b) (w-u) Y₁ (m-j)+shock a w z Y₀ m (a-b) (w-u) (z-t₀) Y₁ (m-j)
 let income:=fastLine a w Y₀ m+δ
 decide (out≤ income) && bulkTest b u a w z p t₀ r₀ m j (income-out)

theorem rebate_sound(hc:Y₁≤Y₀)(h:Fits a w z p Y₀ m)
  (h':Fits (a-b) (w-u) (z-t₀) (p-r₀) Y₁ (m-j))
  (he:rebateTest b u a w z p t₀ r₀ Y₀ Y₁ m j δ=true):
  bill a w z p (a+w-Y₀) m ≤
  δ+bill (a-b) (w-u) (z-t₀) (p-r₀) (a-b+(w-u)-Y₁) (m-j):=by
 simp only[rebateTest,Bool.and_eq_true,decide_eq_true_eq,fastLine_eq] at he
 have hb:=bulkTest_sound he.2
 rw[add_comm δ]
 refine compare_bill (d:=m-j+(w-u)+a+4*z-(m+w+(a-b)+4*(z-t₀)))
  (X₀:=m-j+(w-u)+Y₁-(a-b+4*(z-t₀))) hc h h' (by omega) (by omega) ?_
 unfold bulk at hb
 unfold shock at he hb
 omega

end Aster71.Bevel
end
end
end BevelBill
