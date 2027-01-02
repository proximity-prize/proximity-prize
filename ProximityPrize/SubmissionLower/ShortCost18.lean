import ProximityPrize.SubmissionLower.EarlyKit20
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
noncomputable section
namespace aaa.adH
open Biv Biv.dFC
namespace ShortFee18
open bdV.nPq
def order(b u a w y l t j δ:ℕ):=
 let z:=localY b u a w y t
 let v:=Nat.sub (Nat.add z l) (Nat.add b u)
 let out:=gdI (Nat.sub a b) (Nat.sub w u) v (Nat.sub t j)
 let aaP:=Nat.add (gdI a w z t) δ
 decide (b+u≤l+z∧Flat.nPC a w z t∧Flat.nPC (a-b) (w-u) v (t-j)) &&
  (decide (out≤ aaP)&&nPG b u a w t j (Nat.sub aaP out))
theorem order_eq(b u a w y l t j δ:ℕ):
 order b u a w y l t j δ=Flat.bkk b u a w y l t j δ:=by
 simp only[order,nPP,nPN,aeI.nPD,nPH,Flat.bkk,Flat.step]<;>rfl
def aml(b u a w m j δ:ℕ):=
 decide (w≤a∧w-u≤a-b∧w≤2*w+1∧w-u≤2*(w-u)+1∧w-u≤w-u∧
   aek a w m≤δ+aek (a-b) (w-u) (m-j))
theorem bulk_eq(b u a w m j δ:ℕ):aml b u a w m j δ=bhb b u a w w w u u m j δ:=by
 simp only[aml,bhb,if_pos (le_refl w),nQe,nPr.nQe]
def ajs(b u a w L₀ L₁ m e δ:ℕ):=
 if L₀<a+w then
  let y:=a+w-L₀
  decide (b≤a∧u≤w∧L₁≤a+w-y) && Flat.biL (a-b) (w-u) m &&
   Flat.check (fun j=>order b u a w y L₁ (Nat.sub m (Nat.mul e j)) j δ) (b+u+1)
 else
  decide (b≤a∧u≤w∧u≤w∧u≤w∧L₁≤L₀) &&
  nPL (a-b) (w-u) (w-u) (w-u) m &&
  (decide (a-b+(w-u)≤L₀-L₁) &&
   aaq.check (fun j=>aml b u a w (Nat.sub m (Nat.mul e j)) j δ) (b+u+1))
theorem meter_eq(b u a w L₀ L₁ m e δ:ℕ):
 ajs b u a w L₀ L₁ m e δ=bkl b u a w w w L₀ u u L₁ m e δ:=by
 simp only[ajs,bkl,and_true,Flat.ajs,order_eq,bulk_eq,nPM]
 split_ifs with h
 · rfl
 rw[bkg,if_pos (le_of_not_gt h)]<;>rfl
end ShortFee18
def shortCheckF (M b u a w l d c g₀ g₁ i:ℕ) (x:atH):=
 let L₀:=a+w-x.trim
 let L₁:=b+g₁
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁∧(g₀=g₁∨a-b+(w-u)≤L₀-L₁)) &&
 ready a w w w L₀ && ready (a-b) (w-u) (w-u) (w-u) (L₀-L₁) &&
 decide (d≤e∧(i=131071*b∨(131071+M)*b≤ i)∧max i ((131071+M)*b)≤j ∧
  e*(j+178276-131071)+j+131071*(a-b)≤m*178276) &&
  bkd b u a w w w L₀ u u L₁ l m e δ c i 0 && bkd b u a w w w L₀ u u L₁ l m e δ c (max i ((131071+M)*b)) M &&
  bkd b u a w w w L₀ u u L₁ l m e δ c j 0 && bkd b u a w w w L₀ u u L₁ l m e δ c j M &&
  ShortFee18.ajs b u a w L₀ L₁ m e δ
theorem shortCheckF_eq(M b u a w l d c g₀ g₁ i:ℕ)(x:atH):
 shortCheckF M b u a w l d c g₀ g₁ i x=x.n4K M b u a w w w u u l d c g₀ g₁ i:=by
 simp only[shortCheckF,atH.n4K,ShortFee18.meter_eq]
def shortPackF (M b u a w l d c g₀ g₁ j:ℕ):ℕ→List atH→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>shortCheckF M b u a w l d c g₀ g₁ i x &&
   shortPackF M b u a w l d c g₀ g₁ j (x.top+1) xs
theorem shortPackF_eq(M b u a w l d c g₀ g₁ j i:ℕ)(xs:List atH):
 shortPackF M b u a w l d c g₀ g₁ j i xs=n4N M b u a w w w u u l d c g₀ g₁ j i xs:=by
 induction xs generalizing i with
 | nil=>rfl
 | cons x xs ih=>rw[shortPackF,n4N,shortCheckF_eq,ih]
theorem shortAgreeF {M b u a w l d c g₀ g₁ i j:ℕ} {xs:List atH}
 (hx:shortPackF M b u a w l d c g₀ g₁ j i xs=true):
 hQb M b u a w w w u u l d c i j g₀ g₁:=by
 rw[shortPackF_eq] at hx
 exact hWM hx
theorem agreeS {b u a w l d c g₀ g₁ i j:ℕ} {xs:List atH}
 (hx:shortPackF 890 b u a w l d c g₀ g₁ j i xs=true):
 Coverage b u a w w w u u l d c i j g₀ g₁:=
 fun h L g=>shortAgreeF hx h L g le_rfl
end aaa.adH
end
