import ProximityPrize.SubmissionLower.HingeCrest
import ProximityPrize.SubmissionLower.ScalarGrid
import ProximityPrize.SubmissionLower.BevelBend
import ProximityPrize.SubmissionLower.BevelRate
import ProximityPrize.SubmissionLower.BevelSpan
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1600000
namespace Aster71.Hinge
open Finset
variable{a w p P R b m k v r t j u δ:ℕ}
theorem odd_tail(hR:0<R)(hv:m+P+R≤a+v):
  tail a m P R≤tail a m P (R-1)+(R+1)*triangle (v-1):=by
 unfold tail
 rw[sum_range_succ']
 rw[Nat.sub_zero,show R-1+1=R by omega]
 refine Nat.add_le_add (sum_le_sum fun i hi=> ?_) ?_
 · rw[show R-(i+1)=R-1-i by omega]
 unfold tailLoss
 rw[show(R+1)*triangle (v-1)= ∑_∈range (R+1),triangle (v-1) by rw[sum_const,card_range,smul_eq_mul]]
 exact sum_le_sum fun i _=>(loss_mono _ (by omega:m+P+R-(a+2*i)≤v)).trans (budget_loss ..)
def spare(w p:ℕ):=2*tri (w/2-p)
theorem odd_correction(hw:w%2=1)(hp:2*p≤w):
  correction a w p m≤correction a (w-1) p m +
   spare w p*triangle (peak a w p m-1):=by
 rw[correction,correction,spare,tri_eq,triangle,show(w-1)/2=w/2 by omega,
  mul_sum,sum_mul,←sum_add_distrib]
 refine sum_le_sum fun i hi=> ?_
 rw[mem_range] at hi
 rw[show w-1-2*(p+1+i)=w-2*(p+1+i)-1 by omega,
   show 2*(w/2-p-i)=w-2*(p+1+i)+1 by omega]
 exact odd_tail (by omega) (by unfold peak;omega)
def budgetPair(a w p m b u r j:ℕ):=
 if u=6 then budgetTail a w p m b r j else
  budgetTail a (w-1) p m b r j+spare w p*tri (peak a w p m-1)
theorem pair_correction(hp:3≤p)(hw:2*(p+1)+1≤w)(hb:b≤a)(hj:j≤m)
  (hu:u=6∨u=7∧w%2=1)(hr:r=2∨r=3):
  correction a w p m≤correction (a-b) (w-u) (p-r) (m-j)+budgetPair a w p m b u r j:=by
 unfold budgetPair
 rcases hu with rfl|⟨rfl,ho⟩
 · rw[if_pos rfl]
   exact both hp (by omega) hb hj hr
 rw[if_neg (by decide:¬ (7:ℕ)=6),tri_eq,←Nat.add_assoc,show w-7=w-1-6 by omega]
 exact(odd_correction ho (by omega)).trans
  (Nat.add_le_add_right (both hp (by omega) hb hj hr) _)
def pairFee(a w k m b u t j:ℕ):=
 Trim.changeFee (w-3*(k+1)) (w-u-3*(k-t+1)) (Trim.arg w m a k)
  (Trim.arg (w-u) (m-j) (a-b) (k-t))
def pairApproved(a w k p b u t r m δ j:ℕ):Bool:=
 allowed a w k p m && allowed (a-b) (w-u) (k-t) (p-r) (m-j) &&
  decide (b≤a∧j≤m∧w-u-3*(k-t+1)≤w-3*(k+1)∧3≤p∧2*(p+1)+1≤w ∧
   (u=6∨u=7∧w%2=1)∧(r=2∨r=3) ∧
   value a w k p m+12*(pairFee a w k m b u t j+budgetPair a w p m b u r j:ℕ) ≤
   12*(δ:ℤ)+value (a-b) (w-u) (k-t) (p-r) (m-j))
theorem pairApproved_le(h:pairApproved a w k p b u t r m δ j=true):
  bill a w k p m≤δ+bill (a-b) (w-u) (k-t) (p-r) (m-j):=by
 simp only[pairApproved,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨h₁,h₂⟩,hb,hj,hk,hp,hw,hu,hr,hg⟩:=h
 have x:=bill_value (allowed_scope h₁)
 have y:=bill_value (allowed_scope h₂)
 have he:=pair_correction hp hw hb hj hu hr
 have hf:Trim.errorFix (a-b) (w-u) (k-t) (m-j)≤Trim.errorFix a w k m+pairFee a w k m b u t j:=by
  unfold Trim.errorFix pairFee
  exact Trim.change_bound hk (Nat.sub_le k t)
 omega
end Aster71.Hinge
end
section
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel
set_option backward.isDefEq.respectTransparency false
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
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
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
  decide (t₀=2∧u=6∧3*z≤w∧3*(z-2)≤w-6) && Hinge.approved a w z p b r₀ m δ j
 else decide (3*z≤w∧3*(z-t₀)≤w-u) && Hinge.pairApproved a w z p b u t₀ r₀ m δ j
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
   exact Hinge.approved_le hh
 rw[Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨hz,hk⟩,hh⟩:=hh
 rw[bulk,bulk,←Hinge.bill_eq hz,←Hinge.bill_eq hk]
 exact Hinge.pairApproved_le hh
end Aster71.Bevel
end
end
section
set_option linter.all false
set_option Elab.async false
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
  naU4 x≤naU4 y+((d+2)/3+1):=by
 unfold naU4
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
 have ha:surplus a' w' z' Y₁ m'= ∑v∈S,naU4 (corner a' w' z' m' v):=by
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
def checksFit(a w z p Y₀ m:ℕ):=decide (
  2*w≤a∧2*Y₀≤w∧Y₀≤2*z∧Y₀≤p ∧
  m+Y₀≤a∧m+w+3*Y₀≤a+4*p∧m+w+Y₀≤a+2*(z+p))
theorem fit_sound(h:checksFit a w z p Y₀ m=true):Fits a w z p Y₀ m:=by
 simp only[checksFit,decide_eq_true_eq] at h
 obtain⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩:=h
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
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section BevelMeter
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
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable {L₀ L₁ t₀ δ localY₀ localY₁ X₀:ℕ}
def meterTestB (b u a w z p L₀ t₀ r₀ L₁ m e δ:ℕ):=
 decide (b≤a∧u≤w∧t₀≤z∧r₀≤p∧L₁≤L₀) &&
 hotTest (a-b) (w-u) (z-t₀) (p-r₀) m &&
 (if a+w≤L₀ then
   decide (a-b+(w-u)≤L₀-L₁) &&
   Tests.check (fun j=>bulkTest b u a w z p t₀ r₀ (m-e*j) j δ) (b+u+1)
  else
   let y:=a+w-L₀
   let v:=a-b+(w-u)-(L₀-L₁)
   decide (L₀-L₁≤a-b+(w-u)∧v≤y) &&
   checksFit a w z p y m && checksFit (a-b) (w-u) (z-t₀) (p-r₀) v m &&
   Tests.check (fun j=>rebateTest b u a w z p t₀ r₀ y v (m-e*j) j δ) (b+u+1))
theorem meter_soundB (h:meterTestB b u a w z p L₀ t₀ r₀ L₁ m e δ=true):
  MeterC b u a w z p L₀ t₀ r₀ L₁ m e δ:=by
 unfold meterTestB at h
 rw[Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨ha,hw,hz,hp,hL⟩,ht⟩,h⟩:=h
 refine⟨ha,hw,hz,hp,hL,hotTest_sound ht,fun j hj=> ?_⟩
 refine⟨L₀,le_rfl,?_⟩
 rw[Nat.add_mul,one_mul,Nat.sub_add_eq]
 split at h
 next h₀=>
  rw[Bool.and_eq_true,decide_eq_true_eq] at h
  rw[bill_full h₀,bill_full h.1]
  have hv:=Tests.checked h.2 (Nat.lt_succ_of_le hj)
  exact bulkTest_sound hv
 next h₀=>
  simp only[Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨⟨hv,hy⟩,h₁⟩,h₂⟩,h⟩:=h
  have he:=Tests.checked h (Nat.lt_succ_of_le hj)
  have hh:=rebate_sound (δ:=δ) (j:=j) hy ((fit_sound h₁).lower (Nat.sub_le m (e*j)))
   ((fit_sound h₂).lower ((Nat.sub_le _ _).trans (Nat.sub_le m (e*j))))
   he
  rwa[Nat.sub_sub_self (le_of_not_ge h₀),Nat.sub_sub_self hv] at hh
/-- Use a separate slope for every contact order when no individual
coordinate or pair cutoff is active. -/
def ticketMeter (b u a w z p L₀ t₀ r₀ L₁ m e δ:ℕ):=
 if L₀<a+w∧z=w∧p=w∧t₀=u∧r₀=u then
  Flat.meter b u a w (a+w-L₀) L₁ m e δ
 else meterTestB b u a w z p L₀ t₀ r₀ L₁ m e δ
theorem ticketMeter_sound (h:ticketMeter b u a w z p L₀ t₀ r₀ L₁ m e δ=true):
  MeterC b u a w z p L₀ t₀ r₀ L₁ m e δ:=by
 unfold ticketMeter at h
 split at h
 next h₀=>
  obtain⟨hl,hz,hp,ht,hr⟩:=h₀
  subst z p t₀ r₀
  simp only[Flat.meter,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hb,hu,hL⟩,ht⟩,hs⟩:=h
  rw[Nat.sub_sub_self hl.le] at hL
  refine⟨hb,hu,hu,hu,hL,Flat.hotTest_sound ht,fun j hj=> ?_⟩
  have hh:=Flat.checked hs (Nat.lt_succ_of_le hj)
  simp only[Flat.testOrder,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain⟨⟨hz,hx,hy⟩,hc⟩:=hh
  let localY:=Flat.localTrim b u a w (a+w-L₀) (m-e*j)
  have hY:localY≤a+w-L₀:=min_le_left ..
  have hZ:b+u≤L₁+localY:=hz
  refine⟨a+w-localY,by omega,?_⟩
  have hq:=Flat.step_sound (Flat.plain_of hx) (Flat.plain_of hy) hc
  rw[Nat.succ_mul,←Nat.sub_sub,show a+w-localY-L₁=a-b+(w-u)-(localY+L₁-(b+u)) by omega]
  exact hq
 next=>exact meter_soundB h
end Aster71.Bevel
end
end
end BevelMeter
section BevelCorner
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
variable {K₀:Type} [Field K₀] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form K₀} {x y:Shape} {α β:K₀}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial K₀)
local notation "xx" => MvPolynomial.X (R:=Polynomial K₀) (σ:=Coord)
open Swell Biv
variable {L₀ L₁ t₀ δ localY₀ localY₁ X₀:ℕ}
open Banner
variable {k i' h' k':ℕ}
def GoodB (b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 debitC l a w z q₀ L₀ t₀ r₀ L₁ b u n h δ c<creditC l a w z q₀ L₀ t₀ r₀ L₁ b u n L h
theorem GoodB.linear (hp:0<p+q)
  (hj:OnLine p q i j k) (hh:OnLine p q i' h' k')
  (hi:allowed (131071+i') i m e) (hd:allowed (131071+h') j m e)
  (hk:allowed (131071+k') k m e)
  (h₀:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i i') (h₁:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c k k'):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j h':=by
 have ht:=hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
 have hr:=((((((ht.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))).add
  (OnLine.fixed p q (131071*Bevel.degree a w z q₀ L₀))).add (hh.right (Bevel.depth a w z q₀ L₀))).add
  (OnLine.fixed p q (262144*δ))).add (OnLine.fixed p q c)).scale (l+1)).add
  (hh.right (Bevel.poles a w z q₀ L₀))
 have hs:=(((((ht.right (Bevel.count a w z q₀ L₀)).add (hj.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (OnLine.fixed p q (131071*Bevel.degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (hh.right (Bevel.depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).scale (l+1)).add (hh.right (Bevel.poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))
 exact hr.below.strict hs hp h₀ h₁
theorem GoodB.trapezoid (hs:allowed 131071 j m e)
  (hi:i=131071*b∨132023*b≤ i) (hj:max i (132023*b)≤j)
  (h₀:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0) (h₁:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132023*b)) 952)
  (h₂:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0) (h₃:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 952)
  (hh:h≤952) (hl:i≤L) (hr:L≤j) (hd:(131071+h)*b≤L):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights (Nat.zero_le _) hh
 have hh₀:=(max_le hl hd)
 have hx:=allowed_page hs (hh₀.trans hr) hh
 have hy:=allowed_page hs le_rfl hh
 have hA:=GoodB.linear hp (page_line hh hq hi) hq
  (allowed_page hs (hl.trans hr) (by decide)) hx
  (allowed_page hs hj le_rfl) h₀ h₁
 have hB:=GoodB.linear hp (OnLine.fixed p q j) hq
  (allowed_page hs le_rfl (by decide)) hy
  (allowed_page hs le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact GoodB.linear hp hr' (OnLine.fixed r s h) hx (allowed_page hs hr hh) hy hA hB
def cornerB (b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 decide ((l+1)*(n*valueCount (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*valueDegree a w z q₀ L₀+h*valueDepth a w z q₀ L₀+262144*δ+c)
  +h*valuePoles a w z q₀ L₀ <
  (l+1)*(n*valueCount a w z q₀ L₀+L*valueCount (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*valueDegree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+
   h*valueDepth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))+h*valuePoles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
theorem corner_soundB (ha:Model a w z q₀) (ht:Model (a-b) (w-u) (z-t₀) (q₀-r₀))
  (h₁:Fit a w z q₀ (a+w-L₀))
  (h₂:Fit (a-b) (w-u) (z-t₀) (q₀-r₀) (a-b+(w-u)-(L₀-L₁)))
  (hc:cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h=true):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:=by
 unfold GoodB
 dsimp only[debitC,creditC]
 rw[←valueCount_eq h₁ ha,←valueCount_eq h₂ ht,←valueDegree_eq h₁ ha,
  ←valueDegree_eq h₂ ht,←valueDepth_eq h₁ ha,←valueDepth_eq h₂ ht,
  ←valuePoles_eq h₁ ha,←valuePoles_eq h₂ ht]
 exact of_decide_eq_true hc
end Aster71.Bevel
end
end
end BevelCorner
section BevelFund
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
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable {L₀ L₁ t₀ δ localY₀₀ localY₀₁ X₀:ℕ}
open Banner
variable {g g₀ g₁:ℕ}
def ready (a w z p L:ℕ):=
 modelTest a w z p && checksFit a w z p (a+w-L) 0
theorem ready_sound (hh:ready a w z p L=true):
  Model a w z p∧Fit a w z p (a+w-L):=by
 rw[ready,Bool.and_eq_true] at hh
 exact⟨modelTest_sound hh.1,(fit_sound hh.2).toFit⟩
structure Ticket where
 depth:ℕ
 scale:ℕ
 top:ℕ
 charge:ℕ
 trim:ℕ
def Ticket.check (b u a w z q₀ t₀ r₀ l d c g₀ g₁ i:ℕ) (x:Ticket):=
 let L₀:=a+w-x.trim
 let L₁:=b+g₁
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁∧(g₀=g₁∨a-b+(w-u)≤L₀-L₁)) &&
 ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
 decide (d≤e∧(i=131071*b∨132023*b≤ i)∧max i (132023*b)≤j ∧
  e*(j+178295-131071)+j+131071*(a-b)≤m*178295) &&
  cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132023*b)) 952 &&
  cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 952 &&
  ticketMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ
def FundsB (b u a w z q₀ t₀ r₀ l d c g L h:ℕ):=
 ∃L₀ L₁ m e δ,b+g≤L₁∧(b+g=L₁∨a-b+(w-u)≤L₀-L₁)∧d≤e ∧
  allowed (131071+h) L m e∧Funded b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c
theorem Ticket.sound (x:Ticket) (hg:g₀≤g) (hg':g≤g₁)
  (hx:x.check b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
  (hh:h≤952) (hl:i≤L) (hr:L≤x.top) (hd:(131071+h)*b≤L):
  FundsB b u a w z q₀ t₀ r₀ l d c g L h:=by
 rcases x with ⟨m,e,j,δ,localY₀⟩
 simp only[check,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 obtain⟨hM,hF⟩:=ready_sound hA
 obtain⟨hN,hG⟩:=ready_sound hB
 obtain⟨hL,hL₀,hL₁,hg₁⟩:=ht
 change L≤j at hr
 have ha:allowed 131071 j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178295-(131071+h)≤j+178295-131071 by omega)
  unfold limitAt
  omega
 exact⟨a+w-localY₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
  (fun h=>congrArg (b+·) (by omega:g=g₁)),he,allowed_page ha hr hh,
  ticketMeter_sound hm,hL,hL₀,hL₁,hw,
  GoodB.trapezoid ha hi hj (corner_soundB hM hN hF hG h₀)
   (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂)
   (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩
end Aster71.Bevel
end
end
end BevelFund
section BevelCoverage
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
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable {L₀ L₁ t₀ δ localY₀ localY₁ X₀:ℕ}
variable {g₀ g₁ g₂ i':ℕ}
def Coverage (b u a w z q₀ t₀ r₀ l d c i j g₀ g₁:ℕ):=
 ∀h L g,h≤952→(131071+h)*b≤L→i≤L→ L<j→ g₀≤g→ g≤g₁ →
  FundsB b u a w z q₀ t₀ r₀ l d c g L h
def pack (b u a w z q₀ t₀ r₀ l d c g₀ g₁ j:ℕ):ℕ→ List Ticket→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>x.check b u a w z q₀ t₀ r₀ l d c g₀ g₁ i &&
   pack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (x.top+1) xs
theorem agree {xs:List Ticket}
  (hx:pack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i xs=true):
  Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁:=by
 induction xs generalizing i with
 | nil=>
  rw[pack,decide_eq_true_eq] at hx
  intro h L g hh hd hl hr hg hk
  omega
 | cons x xs ih=>
  rw[pack,Bool.and_eq_true] at hx
  intro h L g hh hd hl hr hg hk
  by_cases he:L≤x.top
  · exact x.sound hg hk hx.1 hh hl he hd
  exact ih hx.2 h L g hh hd (by omega) hr hg hk
theorem Coverage.join (h₀:Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
  (h₁:Coverage b u a w z q₀ t₀ r₀ l d c j i' g₀ g₁):
  Coverage b u a w z q₀ t₀ r₀ l d c i i' g₀ g₁:=by
 intro h L g hh hd hl hr hg hk
 rcases lt_or_ge L j with he|he
 · exact h₀ h L g hh hd hl he hg hk
 exact h₁ h L g hh hd he hr hg hk
theorem Coverage.stack (h₀:Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
  (h₁:Coverage b u a w z q₀ t₀ r₀ l d c i j (g₁+1) g₂):
  Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₂:=by
 intro h L g hh hd hl hr hg hk
 rcases le_or_gt g g₁ with he|he
 · exact h₀ h L g hh hd hl hr hg he
 exact h₁ h L g hh hd hl hr he hk
def MapReady (b u a w z q₀ t₀ r₀ l d c:ℕ):=
 Coverage b u a w z q₀ t₀ r₀ l d c (131071*b) ((b+u)*178295+1) 0 u
theorem choose_funds (hm:MapReady b u a w z q₀ t₀ r₀ l d c)
  (hh:h≤952) (hd:(131071+h)*b≤L) (hr:L≤(b+u)*178295) (H:Form k)
  (hb:H.totalDegree=b) (hu:Raw.index H=u):
  ∃L₀ L₁ m e δ,topSlope H≤L₁∧(topSlope H=L₁∨a-b+(w-u)≤L₀-L₁)∧d≤e ∧
   allowed (131071+h) L m e∧Funded b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c:=by
 have⟨hs,ht⟩:=slope_range H
 rw[hb] at hs
 rw[hb,hu] at ht
 have hx:=hm h L (topSlope H-b) hh hd ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
  (Nat.lt_succ_of_le hr) (Nat.zero_le _) (by omega)
 rwa[FundsB,Nat.add_sub_of_le hs] at hx
end Aster71.Bevel
end
end
end BevelCoverage
end
section
set_option autoImplicit false
set_option Elab.async false
namespace Aster71.Bevel
-- For a fixed page the lower bound on depth is the ceiling in Ticket.check.
-- Record each excess over that bound. The fields from low to high are top
-- (23 bits), excess scale (11 bits), charge (c bits), trim (r bits) and
-- excess depth (s bits). Zero widths denote a zero field throughout a run.
def ticketRows(A d c r s:ℕ):ℕ→ℕ→ List Ticket
 | 0,_=>[]
 | n+1,v=>
  let j:=v%8388608
  let e:=d+v/8388608%2048
  let t:=v/17179869184
  let u:=t/2^c
  let w:=u/2^r
  let m:=(e*(j+47224)+j+131071*A+178294)/178295+w%2^s
  ⟨m,e,j,t%2^c,u%2^r⟩ :: ticketRows A d c r s n (w/2^s)
end Aster71.Bevel
end
