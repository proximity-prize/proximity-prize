import ProximityPrize.SubmissionLower.EntrySharedRank
import ProximityPrize.SubmissionLower.EntryMinorTable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 50000

noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{W V:Trial}{D:Window}{x:ℚ}
theorem thinMargin{y:ℕ}(hf:0<f)(hq:0<q)
  (hh:194000*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f)):
  194000*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6)≤(ε:ℚ)^2*f:=by
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rcases le_total (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) with ha|ha
 · rw[min_eq_left ha] at hh
   have he:194000*(y:ℚ)*p*(6*(720*n)+3*κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
   refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
   rw[density_eq,Nat.cast_mul,Nat.cast_ofNat]
   field_simp
   linarith only[he]
 rw[min_eq_right ha] at hh
 have he:194000*(y:ℚ)*p*(12*(720*n)+κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
 refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) ?_
 rw[density_eq,Nat.cast_mul,Nat.cast_ofNat]
 field_simp
 linarith only[he]

def thinSlopes:ℕ→ List SlopeBand
 | 2=>[⟨120,0,146787053575,146787053575⟩,
   ⟨195,53,145064006497,1362683941562⟩,
   ⟨293,32,142812558315,877979311562⟩,
   ⟨449,21,139228620393,621681802212⟩,
   ⟨736,13,132635093575,431296587082⟩,
   ⟨1208,8,121791383964,305583072276⟩,
   ⟨1985,4,103940616237,195836460393⟩,
   ⟨2085,3,101643220133,170565103250⟩]
 | 3=>[⟨154,0,148062159360,148062159360⟩,
   ⟨270,41,145369127463,1097216607983⟩,
   ⟨443,23,141352795411,675316016191⟩,
   ⟨735,14,134573784087,459594874997⟩,
   ⟨1239,8,122873024814,308599362477⟩,
   ⟨2032,4,104462901593,197326070425⟩,
   ⟨2089,3,103139601437,172786978061⟩]
 | 4=>[⟨188,0,149331639705,149331639705⟩,
   ⟨352,33,145484589471,919586160900⟩,
   ⟨623,17,139127573536,537907170939⟩,
   ⟨1117,9,127539507588,338658117978⟩,
   ⟨1830,5,110814222120,228102339004⟩,
   ⟨2093,3,104644867172,175017737302⟩]
 | 5=>[⟨222,0,150595494610,150595494610⟩,
   ⟨434,28,145571210247,809155937520⟩,
   ⟨791,14,137110504974,468902868611⟩,
   ⟨1421,7,122179848610,288076030429⟩,
   ⟨2097,4,106159017338,200956835520⟩]
 | _=>[]

def thinTop(_:ℕ):=292

def Thinhv(b u s:ℕ):=
 let v:=ThinvRate u
 (120*b*v+18*u*s-220*u*v)*v^2

def Thinmv(b u s a w:ℕ):=
 let v:=ThinvRate u
 v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)



theorem Thinhv_eq(hs:33*ThinvRate u≤ s)(b:ℕ):(Thinhv b u s:ℚ)=ThincostH b u s:=by
 have he:220*u*ThinvRate u≤120*b*ThinvRate u+18*u*s:=by
  have hx:=Nat.mul_le_mul_left u hs
  nlinarith only[hx,Nat.zero_le (u*ThinvRate u),Nat.zero_le (b*ThinvRate u)]
 unfold Thinhv ThincostH
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring

theorem Thinmv_eq(hs:33*ThinvRate u≤ s)(b a w:ℕ):
  (Thinmv b u s a w:ℚ)=ThincostM b u s a w:=by
 have he:220*u*w*ThinvRate u≤20*ThinvRate u*(6*u*a+6*w*b)+12*u*w*s:=by
  have hx:=Nat.mul_le_mul_left (u*w) hs
  have hz:=Nat.zero_le (20*ThinvRate u*(6*u*a+6*w*b))
  nlinarith only[hx,hz,Nat.zero_le (u*w*ThinvRate u)]
 unfold Thinmv ThincostM
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
def thinValidI(A h k c z d f κ n l j:ℕ):=
 0<h∧0<k∧0<d∧0<f ∧
  (if j=1 then coupledCenteredI A h k c z d f κ n
   else scanSlope coupledBudget A h k z d f κ n 0 (thinSlopes j)=true)
instance:Decidable (thinValidI A h k c z d f κ n l j):=by unfold thinValidI;infer_instance
theorem thinValidI.sound(Thinhv:thinValidI A h k c z d f κ n l j):
  Valid h k c z ((d:ℚ)/f) n l A κ midLongSum:=
 by
  obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=Thinhv
  split at h₅
  · exact coupledCenteredI.sound h₅ h₁ h₂ h₃ h₄ l
  exact scanSlope.valid h₅ h₁ h₃ h₄ coupledBudget_lt c l
def thinGateI(b u r t z n m L₀ s f κ ε p q j:ℕ):=
 let k:=Thinmv b u s b u
 let c:=Thinmv b u s r t
 let y:=Thinmv b u s 144503 63003
 0<b∧0<u∧z*b≤144500∧z*u≤63000 ∧
  33*ThinvRate u≤ s∧5920≤ s∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*ThinvRate u ∧
  194000*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
  thinValidI (occI 144500 63000 b u r t z) (Thinhv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance:Decidable (thinGateI b u r t z n m L₀ s f κ ε p q j):=by
 unfold thinGateI;dsimp only;infer_instance

theorem thinGateI.sound(hg:thinGateI b u r t z n m L₀ s f κ ε p q j):
  ThinGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) midLongSum:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
 · rw[←Thinhv_eq hs]
   exact_mod_cast hg'.1
 · rw[←Thinmv_eq hs]
   exact_mod_cast hk
 · rw[←Thinmv_eq hs]
   exact thinMargin hg'.2.2.2.1 hq he
 rw[←Thinhv_eq hs,←Thinmv_eq hs,←Thinmv_eq hs,←Thinmv_eq hs,density_eq,
  ←occI_eq hb hu ha hw]
 have hh':Valid (Thinhv b u s) (Thinmv b u s b u) (Thinmv b u s r t)
   (↑(Thinmv b u s 144503 63003+ε+z*Thinmv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ midLongSum:=thinValidI.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
def thinWindowI(D:Window)(u r t z n f:ℕ):=
 let κ:=max (Thinmv D.lo u D.left D.lo u) (Thinmv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=ThinvRate u
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 D.hi≤292∧0<D.eps ∧
  thinGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
  thinGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance:Decidable (thinWindowI D u r t z n f):=by
 unfold thinWindowI;dsimp only;infer_instance

theorem thinWindowI.sound(h:thinWindowI D u r t z n f)(hu:3≤u)(hl:D.lo≤b)(Thinhv:b≤D.hi):
  ThinLicensed 144500 63000 b u r t z n f midLongSum:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact ThinLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Thinhv


def thinAllowance(u:ℕ):=2069*u*1000000000000

def thinScan:ℕ→ List Window→Bool
 | i,[]=>decide (102< i)
 | i,D::Ds=>decide (D.lo=(i+2)/3∧thinTop i≤D.hi∧coupledLight D.lo i 0 0 0 ∧
   thinWindowI D i 0 0 0 (thinAllowance i) 6160000000) && thinScan (i+1) Ds

def ThinPrice(b u:ℕ):=
 (occupancy 7619 3284 b u 0 0 0 7619:ℚ)< midShortSum ∧
 ThinLicensed 144500 63000 b u 0 0 0 (thinAllowance u) 6160000000 midLongSum

theorem thinScan.sound{L:List Window}(hs:thinScan i L=true)(hl:i≤u)
  (hu:95≤u)(hu':u≤102)(hb:b≤thinTop u)(hx:u≤3*b):ThinPrice b u:=by
 induction L generalizing i with
 | nil=>rw[thinScan,decide_eq_true_eq] at hs;omega
 | cons d ds ih=>
  rw[thinScan,Bool.and_eq_true,decide_eq_true_eq] at hs
  rcases eq_or_lt_of_le hl with rfl|hlt
  · obtain⟨h₁,h₂,h₃,h₄⟩:=hs.1
    exact⟨h₃.sound (by omega),h₄.sound (by omega) (by omega) (by omega)⟩
  exact ih hs.2 hlt

def thinRows:List Window:=[
 ⟨32,292,5920,5920,322016146367,1,2⟩,
 ⟨32,292,5920,5920,324977283463,1,3⟩,
 ⟨33,292,5920,5920,327940461233,1,4⟩,
 ⟨33,292,5920,5920,330905704387,1,5⟩,
 ⟨33,292,5920,5920,333873036719,1,1⟩,
 ⟨34,292,5920,5920,336842481145,1,1⟩,
 ⟨34,292,5920,5920,339814059743,1,1⟩,
 ⟨34,292,5920,5920,342787793784,1,1⟩]

set_option maxHeartbeats 48000000 in
theorem thinReady:thinScan 95 thinRows=true:=by decide+kernel

theorem thinTable(hu:95≤u)(hu':u≤102)(hb:b≤thinTop u)(hx:u≤3*b):
  ThinPrice b u:=
 thinScan.sound thinReady hu hu hu' hb hx

end Aster71.Tests
end
