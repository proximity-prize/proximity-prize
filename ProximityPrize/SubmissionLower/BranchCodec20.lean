import ProximityPrize.SubmissionLower.EarlyKit20
import ProximityPrize.SubmissionLower.FrontEight
import ProximityPrize.SubmissionLower.SpirePaid27x19
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.bF8
open Biv Biv.dFC aab adI
/- As in the earlier LedgerDeck19, use TicketCost18.fastCost4_eq for
   the repeated hot and original bill costs. The bounds of checkCorner
   come from the current MoveCheck18. -/
private def dF4(a w m:ℕ):=
 let n:=max m (a+2*w)
 decide (dF1 a w n≤n*aiJ a w-aFQ a w)
def a4v.dFZ(b u a w l m e r t:ℕ)(x:a4v):Bool:=
 decide (b≤a∧u≤w∧w≤a∧w-u≤a-b∧a≤l) &&
 dF4 (a-b) (w-u) m &&
 aaq.check (fun j=>aaq.check (fun v=>decide
  (dF1 a w (m-e*(v+t*j))+x.aaK*j ≤
   x.base+x.slope*v+dF1 (a-b) (w-u) (m-e*(v+t*j)-v)))
  (b+u+1)) (r+1)
def cff.dFZ(b u L₀ L₁ n₀ n₁ r c:ℕ)(z:Rule)(v:cff):Bool:=
 v.aav.dFZ b u v.a v.w v.l v.m v.e r v.t &&
 decide (0<z.den∧(L₀=131962*b∨132167*b≤L₀)∧132167*b≤L₁ ∧
  v.e*(L₁+v.t*n₁+178276-131962)+L₁+max (v.t*n₁) (131071*(v.a-b))≤v.m*178276) &&
 v.cfi b u L₀ 891 n₀ c z && v.cfi b u L₁ 891 n₀ c z &&
 v.cfi b u (max L₀ (132167*b)) 1096 n₀ c z && v.cfi b u L₁ 1096 n₀ c z &&
 v.cfi b u L₀ 891 n₁ c z && v.cfi b u L₁ 891 n₁ c z &&
 v.cfi b u (max L₀ (132167*b)) 1096 n₁ c z && v.cfi b u L₁ 1096 n₁ c z
theorem dF0:cff.dFZ=cff.check:=by
 funext b u i j a c r f z v
 simp only[cff.dFZ,cff.check,a4v.dFZ,a4v.test,dF4,Biv.hot,dF2]
end aaa.aap.bF8
namespace aaa.adI.dfC
open aap aap.bF8 bGf
variable{G:Goal}{b u N i j m n r d σ agx p m₀:ℕ}{z:Rule}{f:dFG}
private def dF3(b u r i j m n p:ℕ)(row:ai8)(z:Rule)(pack:Bundle):Bool:=
 cfn.test pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p &&
  pack.v.dFZ b u i j m n r pack.o.cap z
theorem dfL(m₀:ℕ)(f:dFG)(xs:dFH)
  (h:dFQ b u N m₀ f=true)
  (hx:dFK (fun l h=>dF3 b u r l h m n f.p
   (dFR b u f) (z.dFI b)) j i xs=true):
  aj0 (dck b u N) b i j r m n z:=by
 apply dFO m₀ f xs h
 unfold dF3 at hx
 unfold cfm.Pad.check
 simpa only[dF0] using hx
private def dF5(dep b u r i j m n p:ℕ)(row:ai8)(z:Rule)(pack:Bundle):Bool:=
 dFY.test dep pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p &&
  pack.v.dFZ b u i j m n r pack.o.cap z
theorem dfN(f:dFG)(xs:dFH)
  (h:f.dFW 2 1 u b u N=true)
  (hx:dFK (fun l h=>dF5 d b u r l h m n f.p
   (f.dFX 2 1 u b u) (z.dFI b)) j i xs=true):
  aj0 (dfE d b u N) b i j r m n z:=by
 apply dFT f xs h
 unfold dF5 at hx
 unfold bCH.check
 simpa only[dF0] using hx
private def dF6(dep σ agx b u r i j m n p:ℕ)(row:ai8)(z:Rule)(pack:Bundle):Bool:=
 (if agx=0 then bGh.test dep σ pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p &&
   decide (pack.v.m≤2*pack.v.a)
  else bGi.test dep σ agx pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p) &&
  pack.v.dFZ b u i j m n r pack.o.cap z
theorem diu(f:dFG)(xs:dFH)
  (h:f.dFW 2 1 u b u N=true)
  (he:bCJ.dFM σ agx b u N f.p)
  (hx:dFK (fun l h=>dF6 d σ agx b u r l h m n f.p
   (f.dFX 2 1 u b u) (z.dFI b)) j i xs=true):
  aj0 (bCJ.bGd d σ agx b u N) b i j r m n z:=by
 apply dFU f xs h he
 unfold dF6 at hx
 unfold bCJ.check
 simpa only[dF0] using hx
end aaa.adI.dfC
end
end
end
section
noncomputable section
namespace aaa.adI.dfC
open aap aap.bF8 Biv.dFC
private def dFE(q d x:ℕ):ℕ:=
 d*(x%(1 <<< q)+1)+(x >>> q)
private def dFD(q d u v:ℕ):
  ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ List (ℕ×ℕ)
 | 0,_,_,_,_,_=>[]
 | n+1,k,y,a,b,t=>
  atom (t%(1 <<< v)) fun z=>
  atom (dFE q d (z%(1 <<< u))) fun i=>
  atom (b*i/a+(z >>> u)-32768) fun j=>
  atom (k+i) fun k=>
  atom (y+j) fun y=>
  (k,y) :: dFD q d u v n k y i j (t >>> v)
private def dFF(q d u v n y h t:ℕ):=
 let f:=dFE q d (t%(1 <<< u))
 let a:=dFE q d ((t >>> u)%(1 <<< u))
 (f,y) :: (match n with
 | 0=>[]
 | m+1=>(f+a,y+h) :: dFD q d u v m (f+a) (y+h) a h (t >>> (u+u)))
def dfH(s:ℕ):ℕ×Bundle:=
 let ku:=((s >>> 347)%2)*71
 let gu:=((s >>> 348)%2)*74
 let bits:=s >>> 443
 ⟨(s%8388608),⟨⟨((s >>> 23)%4194304),((s >>> 45)%2097152),((s >>> 66)%4194304),((s >>> 88)%4194304),((s >>> 110)%32768),((s >>> 125)%16),⟨((s >>> 129)%4835703278458516698824704),
  bits%(1 <<< ku),(bits >>> ku)%(1 <<< gu)⟩⟩,
  ⟨((s >>> 211)%9903520314283042199192993792),((s >>> 304)%4294967296),
   dFF ((s >>> 369)%8) ((s >>> 349)%1048576) ((s >>> 372)%32) ((s >>> 377)%64)
    ((s >>> 336)%2048) ((s >>> 383)%1073741824) ((s >>> 413)%1073741824) (bits >>> (ku+gu))⟩⟩⟩
end aaa.adI.dfC
end
end
