import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import ProximityPrize.SubmissionLower.Scalar024
set_option Elab.async false
set_option linter.all false
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
open aaa
noncomputable section
namespace ce2.Raw
open aaa.aae
open MvPolynomial Finset abk.Geometry abk.agR aae
open scoped Classical
section
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open aaa.aeP (aB4)
open ce2.aeP abk.Protocol
variable{f:Family}{y:K→ Coord→E}{T S₀:Finset K}
 {W:aEl}{D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433][Infinite E]
def aPp(b u:ℕ):=max (b-1) (u-2)
structure aPi(b u n:ℕ) (both:Bool):Prop where
 low:3≤u
 high:u≤5
 degree:b≤18
 main:524000000000000*aBn (aPp b u) (↑(u-2:ℕ))+discard b u≤n
 mixed:both=true→u=5 →
   524000000000000*aBR (aPp b u) (↑(u-2:ℕ))+discard b u≤n
def aPC(L:Type)[Field L][Algebra (Polynomial k) L]
  (H:MvPolynomial Coord (Polynomial k)):=
 pderiv 2 (pderiv 3 (MvPolynomial.map (algebraMap (Polynomial k) L) H))≠0
namespace Rich
variable(h:Rich f y R H m)
include h
theorem graph{both:Bool}(g:Concrete k f y)(hr:Seed f y R)
  (hx:aPi H.totalDegree (index H) n both)
  (hb:aPC E H→ both=true):(akt f y H).card≤n:=by
 let u:=index H
 let b:=H.totalDegree
 let A:=((n:ℚ)-discard b u)/524000000000000
 have hu:3≤u:=hx.low
 have hu':u≤5:=hx.high
 have h₀:b≤18:=hx.degree
 have h₁:aBn (aPp b u) (↑(u-2:ℕ))≤A:=by
  unfold A b u
  linarith only[hx.main]
 have h₂ (hd:pderiv 2 (pderiv 3 (toE H))≠0) (hv:3≤u-2):
   aBR (aPp b u) (↑(u-2:ℕ))≤A:=by
  unfold A b u
  linarith only[hx.mixed (hb hd) (show u=5 by omega)]
 have ht:=h.full.aCm g (h.toAtom.short hr)
  (show u=u-2+2 by omega) (show aPp b u≤17 by unfold aPp;omega)
  (by omega) (by omega) (by change b≤_;unfold aPp;omega) (le_max_right ..) h₁ h₂
 apply Nat.cast_le (α:=ℚ) |>.mp
 exact ht.trans_eq (by unfold A b u;ring)
theorem aPM(g:Concrete k f y)(hr:Seed f y R)
  (hx:aPi H.totalDegree (index H) m true):False:=
 h.aaS.not_ge (h.graph g hr hx (fun _=>rfl))
end Rich
end
section
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open aaa.aeP (aB4)
open ce2.aeP abk.Protocol
variable{f:Family}{y:K→ Coord→E}{T S₀:Finset K}
 {W:aEl}{D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433][Infinite E]
def primary:aEl:=⟨2499,0,0,0,[16,13,8]⟩
def possible(W:aEl)(b u:ℕ):=
 3≤u∧u≤40∧u≤3*b∧b≤W.limit u
theorem Rich.possible(h:Rich f y R H n)(hr:Seed f y R)
  (hw:H.totalDegree≤W.limit (index H)):
  possible W H.totalDegree (index H):=
 ⟨h.full.low,h.toAtom.bound hr,aGb _,hw⟩
def aPh(f:Family)(y:K→ Coord→E)(R H:MvPolynomial Coord (Polynomial k)):=
 index H≤4→ ∀G,Atom R G→5≤ index G →
  (akt f y G).card≤primary.agx (index G)
structure aPj(f:Family) (y:K→ Coord→E) (R H:MvPolynomial Coord (Polynomial k))
  : Prop extends Rich f y R H (primary.agx (index H)) where
 cap:possible primary H.totalDegree (index H)
 choice:aPh f y R H
theorem Seed.initial(hr:Seed f y R)(g:Setup f y):
  ∃H,aPg f y R 1 H primary:=by
 apply hr.retry g (one_dvd _)
 have he:akt f y (1:MvPolynomial Coord (Polynomial k))= ∅ :=
  aPz isUnit_one _ _
 rw[he,card_empty]
 exact lt_of_le_of_lt (Nat.add_le_add_left
  (primary.aE6 (Nat.sub_le 40 _)) _) (by decide)
theorem Seed.select(hr:Seed f y R)(g:Concrete k f y)(hp:primary.aEg):
  ∃H,aPj f y R H:=by
 have hh:∃H,aPg f y R 1 H primary∧aPh f y R H:=by
  by_cases hn:∃H,aPg f y R 1 H primary∧5≤ index H
  · obtain⟨H,h₁,h₂⟩:=hn
    exact⟨H,h₁,fun h=>False.elim (by omega)⟩
  obtain⟨H,hH⟩:=hr.initial g.toSetup
  refine⟨H,hH,fun _ G hG hg=>le_of_not_gt fun he=> ?_⟩
  exact hn ⟨G,⟨hG,by simpa using hG.divides,by rwa[aPT]⟩,hg⟩
 obtain⟨H,hH,hc⟩:=hh
 obtain⟨h₁,h₂⟩:=hH.focus g hr hp (asc.one _ _ _ rfl rfl)
 exact⟨H,h₁,h₁.possible hr h₂,hc⟩
end
section
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open aaa.aeP (aB4)
open ce2.aeP abk.Protocol
variable{f:Family}{y:K→ Coord→E}{T S₀:Finset K}
 {W:aEl}{D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433][Infinite E]
variable{V:aEl}{e v j₀:ℕ}
structure Pair(W V:aEl) (b u n e v:ℕ):Prop where
 degree:V.r≤b+e
 order:V.t≤u+v
 first:Offset b u (primary.agx u) V.z
 second:Offset e v (W.agx v) V.z
 fee:∃m:ℕ,n+m+99+V.agx (40-u-v)<target ∧
  (aPi e v m true∨u≤4∧5≤v∧primary.agx v≤ m)
structure Cascade(W V:aEl) (b u n:ℕ):Prop where
 degree:W.r≤b
 order:W.t≤u
 initial:Offset b u (primary.agx u) W.z
 asW:n+99+W.agx (40-u)<target
 candidates:∀e v,possible W e v→aPi e v (W.agx v) true∨Pair W V b u n e v
 last:∀e v,possible V e v→aPi e v (V.agx v) true
namespace aPj
variable(h:aPj f y R H)(hr:Seed f y R)
include h hr
theorem tKe(g:Concrete k f y)
  (hg:Rich f y R G (W.agx (index G)))
  (hp:Pair W V H.totalDegree (index H) n G.totalDegree (index G)):
  ∃m:ℕ,(akt f y G).card≤ m ∧
   n+m+99+V.agx (40-index H-index G)<target:=by
 obtain⟨m,hm,hg'⟩:=hp.fee
 refine⟨m,?_,hm⟩
 rcases hg' with he|⟨hu,hv,he⟩
 · exact hg.graph g hr he (fun _=>rfl)
 exact(h.choice hu G hg.toAtom hv).trans he
theorem accumulate(g:Concrete k f y)(hw:W.aEg)(hv:V.aEg)
  (hc:Cascade W V H.totalDegree (index H) n):Rich f y R H n:=by
 refine⟨h.toAtom,h.full,lt_of_not_ge fun hn=> ?_⟩
 have hd:=h.toRich.aK5 g.toSetup hc.degree hc.order hc.initial
 obtain⟨G,hG⟩:=hr.retry g.toSetup h.divides
  (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 99) _) hc.asW)
 obtain⟨hg,hg'⟩:=hG.focus g hr hw hd
 rcases hc.candidates _ _ (hg.possible hr hg') with he|hp
 · exact hg.aPM g hr he
 obtain⟨m,hm,hl⟩:=h.tKe hr g hg hp
 have hd':=hG.aK5 g.toSetup h.toRich hg hp.degree hp.order hp.first hp.second
 obtain⟨Q,hQ⟩:=hr.aPN g.toSetup hG h.toRich hn hm hl
 obtain⟨hq,hq'⟩:=hQ.focus g hr hv hd'
 exact hq.aPM g hr (hc.last _ _ (hq.possible hr hq'))
end aPj
end
end ce2.Raw
namespace ce2.aaq
open aaa.aeP (aB4)
open aaa.aae
open ce2.aeP ce2.Raw aae Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:aEl}
section
def hv(b u s:ℕ):=
 let v:=ajQ u
 (120*b*v+18*u*s-220*u*v)*v^2
def mv(b u s a w:ℕ):=
 let v:=ajQ u
 v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)
def fee(b u a w:ℕ):=117765^2*mv b u (ajL b u) a w
theorem aPv(hs:33*ajQ u≤ s)(b:ℕ):(hv b u s:ℚ)=aC5 b u s:=by
 have he:220*u*ajQ u≤120*b*ajQ u+18*u*s:=by
  have hx:=Nat.mul_le_mul_left u hs
  nlinarith only[hx,Nat.zero_le (u*ajQ u),Nat.zero_le (b*ajQ u)]
 unfold hv aC5
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
theorem ajK(hs:33*ajQ u≤ s)(b a w:ℕ):
  (mv b u s a w:ℚ)=aC6 b u s a w:=by
 have he:220*u*w*ajQ u≤20*ajQ u*(6*u*a+6*w*b)+12*u*w*s:=by
  have hx:=Nat.mul_le_mul_left (u*w) hs
  have hz:=Nat.zero_le (20*ajQ u*(6*u*a+6*w*b))
  nlinarith only[hx,hz,Nat.zero_le (u*w*ajQ u)]
 unfold mv aC6
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
theorem ae4(b u a w:ℕ):(fee b u a w:ℚ)=720*slice b u a w:=by
 rw[fee,Nat.cast_mul,ajK (show 33*ajQ u≤ajL b u from le_max_left ..),aeP.slice]
 push_cast
 ring
def Below(b u a w n:ℕ):=fee b u a w<720*n
def aPe(b u n z:ℕ):=
 fee b u 148213 63000+(z+1)*fee b u b u<(z+1)*720*n
instance:Decidable (Below b u a w n):=by unfold Below;infer_instance
instance:Decidable (aPe b u n z):=by unfold aPe;infer_instance
theorem Below.sound(h:Below b u a w n):slice b u a w<n:=by
 have he:(fee b u a w:ℚ)<720*n:=by exact_mod_cast (show fee b u a w<720*n from h)
 rw[ae4] at he
 linarith only[he]
theorem aPe.sound(h:aPe b u n z):Offset b u n z:=by
 have he:(fee b u 148213 63000:ℚ)+((z:ℚ)+1)*fee b u b u<((z:ℚ)+1)*720*n:=by
  unfold aPe at h
  exact_mod_cast h
 rw[ae4,ae4] at he
 unfold Offset aeP.discard
 linarith only[he]
end
section
def aPo(b u n:ℕ)(both:Bool):=
 let s:=aPp b u
 let v:=u-2
 3≤u∧u≤5∧b≤18 ∧
 524000000000000*180*(6*s*v^2)+fee b u b u ≤
  720*n+524000000000000*180*(3*v^3) ∧
 (both=true→u=5 →
  524000000000000*180*(4*s*v^2+(2*v-1)*(4*s*v))+fee b u b u ≤
   720*n+524000000000000*180*((2*v-1)*(3*v^2)))
instance {both:Bool}:Decidable (aPo b u n both):=by
 unfold aPo
 dsimp only
 infer_instance
theorem aPs{p q:ℕ}
  (h:524000000000000*180*p+fee b u b u≤720*n+524000000000000*180*q):
  524000000000000*(((p:ℚ)-q)/4)+aeP.discard b u≤n:=by
 have he:(524000000000000:ℚ)*180*p+fee b u b u≤720*n+524000000000000*180*q:=by
  exact_mod_cast h
 rw[ae4] at he
 unfold aeP.discard
 linarith only[he]
theorem aPt{both:Bool}(h:aPo b u n both):
  aPi b u n both:=by
 obtain⟨hu,hv,hb,h₁,h₂⟩:=h
 refine⟨hu,hv,hb,?_,fun he hs=> ?_⟩
 · have ht:=aPs h₁
   push_cast at ht
   exact ht
 have ht:=aPs (h₂ he hs)
 push_cast at ht
 rw[Nat.cast_sub (by omega:1≤2*(u-2))] at ht
 push_cast at ht
 unfold aBR
 linarith only[ht]
def aPJ(b u s v n:ℕ)(hit:Bool):=
 let w:=if hit then (3:ℕ) else 2
 tJF s v*((6*u+6*w*b)*v+12*u*w*s)*v <
  36*n+tJF s v*(11*u*w*v)*v
instance {hit:Bool}:Decidable (aPJ b u s v n hit):=by
 unfold aPJ
 dsimp only
 infer_instance
theorem aPK{hit:Bool}(h:aPJ b u s v n hit):
  ce2.aae.aFb b u s v hit<n:=by
 let w:=if hit then (3:ℕ) else 2
 have ht:(tJF s v:ℚ)*((6*u+6*w*b)*v+12*u*w*s)*v <
   36*n+tJF s v*(11*u*w*v)*v:=by
  unfold aPJ at h
  dsimp only at h
  exact_mod_cast h
 unfold ce2.aae.aFb
 dsimp only
 unfold w at ht
 linarith only[ht]
end
end ce2.aaq
end
open aaa
section
noncomputable section
namespace ce2.aaq
open aaa.aeP (aB4)
open aaa.aae
open ce2.aeP ce2.Raw aae Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:aEl}
section
def check(p:ℕ→Bool):ℕ→Bool
 | 0=>true
 | n+1=>p n && check p n
theorem checked{p:ℕ→Bool}(h:check p n=true)(hi:i<n):p i=true:=by
 induction n with
 | zero=>omega
 | succ n ih=>
  rw[check,Bool.and_eq_true] at h
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|he
  · exact h.1
  exact ih h.2 he
def aEO(W:aEl)(p:ℕ→ℕ→Bool):=
 check (fun i=>
  let u:=i+3
  check (fun j=>if u≤3*(j+1) then p (j+1) u else true) (W.limit u)) 40
theorem aP7{p:ℕ→ℕ→Bool}(h:aEO W p=true)
  (ha:possible W b u):p b u=true:=by
 obtain⟨hu,hv,ht,hb⟩:=ha
 obtain⟨i,rfl⟩:∃i,u=i+3:=⟨u-3,by omega⟩
 obtain⟨j,rfl⟩:∃j,b=j+1:=⟨b-1,by omega⟩
 have hh:=checked h (show i<40 by omega)
 have he:=checked hh (show j<W.limit (i+3) from hb)
 exact(ite_eq_left ht).symm.trans he
def aP2(W:aEl):=
 check (fun i=>
  let u:=i+1
  [false,true].all (fun hit=>
   let s:=2*(W.width u hit-1)
   let v:=W.tJ6 u hit
   decide (v<s∧aPJ (W.width u hit) u s v (W.agx u) hit))) (40-W.t)
theorem aQa(h:aP2 W=true)
  (hu:0<u)(hv:u+W.t≤40):
  ∀hit:Bool,W.tJ6 u hit<2*(W.width u hit-1) ∧
  ce2.aae.aFb (W.width u hit) u (↑(2*(W.width u hit-1):ℕ)) (W.tJ6 u hit) hit<W.agx u:=by
 obtain⟨i,rfl⟩:∃i,u=i+1:=⟨u-1,by omega⟩
 have hh:=checked h (show i<40-W.t by omega)
 intro hit
 dsimp only at hh
 have ha:=List.all_eq_true.mp hh hit (by cases hit<;>simp)
 exact⟨(of_decide_eq_true ha).1,aPK (of_decide_eq_true ha).2⟩
def aP8(W V:aEl)(b u n a v:ℕ):=
 let burden:=n+99+V.agx (40-u-v)
 let m:=target-burden-1
 V.r≤b+a∧V.t≤u+v∧aPe b u (primary.agx u) V.z ∧
  aPe a v (W.agx v) V.z∧burden<target ∧
  (aPo a v m true∨u≤4∧5≤v∧primary.agx v≤ m)
instance:Decidable (aP8 W V b u n a v):=by
 unfold aP8
 dsimp only
 infer_instance
theorem aP9(h:aP8 W V b u n a v):Pair W V b u n a v:=by
 obtain⟨hb,ht,h₁,h₂,h₃,h₄⟩:=h
 refine⟨hb,ht,h₁.sound,h₂.sound,target-(n+99+V.agx (40-u-v))-1,by omega,?_⟩
 exact h₄.imp_left aPt
end
section
def sfr:aEl:=⟨1534,2,3,23,[]⟩
def corner:aEl:=⟨896,8,3,23,[]⟩
def rVw:aEl:=⟨837,5,4,62,[]⟩
def medium:aEl:=⟨1030,4,4,28,[]⟩
def m0p:aEl:=⟨861,2,5,83,[]⟩
def tKf:aEl:=⟨814,11,3,38,[]⟩
def tKg:aEl:=⟨837,9,4,104,[]⟩
def tKa:aEl:=⟨861,7,5,113,[]⟩
def aQz:=[primary,sfr,corner,rVw,medium,m0p,tKf,tKg,tKa]
def Complete:= ∀W∈aQz,W.aEg
def aP0(W V:aEl)(b u n:ℕ):=
 W∈aQz∧V∈aQz∧W.r≤b∧W.t≤u∧aPe b u (primary.agx u) W.z ∧
  n+99+W.agx (40-u)<target ∧
  aEO W (fun e v=>decide (aPo e v (W.agx v) true∨aP8 W V b u n e v))=true ∧
  aEO V (fun e v=>decide (aPo e v (V.agx v) true))=true
instance:Decidable (aP0 W V b u n):=by unfold aP0;infer_instance
theorem aP1(h:aP0 W V b u n)(hc:Complete):
  W.aEg∧V.aEg∧Cascade W V b u n:=by
 obtain⟨hw,hv,hb,hu,h₁,h₂,h₃,h₄⟩:=h
 refine⟨hc W hw,hc V hv,hb,hu,h₁.sound,h₂,fun e v he=> ?_,fun e v he=> ?_⟩
 · exact(of_decide_eq_true (aP7 h₃ he)).imp aPt aP9
 exact aPt (of_decide_eq_true (aP7 h₄ he))
def tKb(b u:ℕ):=
 if u=3∧8≤b then corner else if u=4∧b=4 then medium else sfr
def tKc(b u:ℕ):=
 target-100-(tKb b u).agx (40-u)
def aP5(b u:ℕ):=
 (b=10∧u=4)∨(b=11∧u=4)∨(b=5∧u=5)∨(b=6∧u=5)∨(b=12∧u=4)∨(b=7∧u=5)∨(b=2∧u=5)∨(b=3∧u=5)∨(b=4∧u=5)∨(b=11∧u=3)∨(b=12∧u=3)∨(b=13∧u=3)∨(b=14∧u=3)∨(b=15∧u=3)∨(b=16∧u=3)∨(b=13∧u=4)∨(b=8∧u=5)∨(b=6∧u=4)∨(b=7∧u=4)∨(b=8∧u=4)∨(b=9∧u=4)∨(b=5∧u=4)∨aPo b u (primary.agx u) true ∨
  (aP0 (tKb b u) sfr b u (tKc b u)∧aPo b u (tKc b u) true)
instance:Decidable (aP5 b u):=by unfold aP5;infer_instance
def aP6(b u:ℕ):Bool:=decide (aP5 b u)
theorem tJ9:aEO primary aP6=true:=by decide+kernel
theorem tJ8(ha:possible primary b u):aP5 b u:=by
 exact of_decide_eq_true (aP7 tJ9 ha)
end
end ce2.aaq
section
namespace ce2.Raw
open aaa.aae
open MvPolynomial Finset abk.Geometry abk.agR aae
open scoped Classical
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open aaa.aeP (aB4)
open ce2.aeP abk.Protocol
variable{f:Family}{y:K→ Coord→E}{T S₀:Finset K}
 {W:aEl}{D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433][Infinite E]
open aaq
theorem tKd(hr:Seed f y R)(g:Concrete k f y)(hc:Complete)
  (nc2:∀H,Rich f y R H 6986000000000000→H.totalDegree=10→index H=4→False)
  (aSW:∀H,Rich f y R H 6986000000000000→H.totalDegree=11→index H=4→False)
  (nWM:∀H,Rich f y R H 6986000000000000→H.totalDegree=5→index H=5→False)
  (nWV:∀H,Rich f y R H 6986000000000000→H.totalDegree=6→index H=5→False)
  (nc6:∀H,Rich f y R H 6986000000000000→H.totalDegree=12→index H=4→False)
  (nW4:∀H,Rich f y R H 6986000000000000→H.totalDegree=7→index H=5→False)
  (nWh:∀H,Rich f y R H 6986000000000000→H.totalDegree=2→index H=5→False)
  (nWt:∀H,Rich f y R H 6986000000000000→H.totalDegree=3→index H=5→False)
  (nWE:∀H,Rich f y R H 6986000000000000→H.totalDegree=4→index H=5→False)
  (grid11_3:∀H,Rich f y R H 6986000000000000→H.totalDegree=11→index H=3→False)
  (grid12_3:∀H,Rich f y R H 6986000000000000→H.totalDegree=12→index H=3→False)
  (grid13_3:∀H,Rich f y R H 6986000000000000→H.totalDegree=13→index H=3→False)
  (grid14_3:∀H,Rich f y R H 6986000000000000→H.totalDegree=14→index H=3→False)
  (grid15_3:∀H,Rich f y R H 6986000000000000→H.totalDegree=15→index H=3→False)
  (grid16_3:∀H,Rich f y R H 6986000000000000→H.totalDegree=16→index H=3→False)
  (nc8:∀H,Rich f y R H 6986000000000000→H.totalDegree=13→index H=4→False)
  (grid8_5:∀H,Rich f y R H 6986000000000000→H.totalDegree=8→index H=5→False)
  (grid6_4:∀H,Rich f y R H 6986000000000000→H.totalDegree=6→index H=4→False)
  (grid7_4:∀H,Rich f y R H 6986000000000000→H.totalDegree=7→index H=4→False)
  (nXd:∀H,Rich f y R H 6986000000000000→H.totalDegree=8→index H=4→False)
  (nXm:∀H,Rich f y R H 6986000000000000→H.totalDegree=9→index H=4→False)
  (grid5_4:∀H,Rich f y R H 6986000000000000→H.totalDegree=5→index H=4→False):
  False:=by
 obtain⟨H,h⟩:=hr.select g (hc primary (by decide))
 rcases tJ8 h.cap with ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | h₀ | ⟨h₁,h₂⟩
 · have test:aP0 tKg sfr 10 4 6986000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=aP1 test hc
   have aXv:Cascade tKg sfr H.totalDegree (index H) 6986000000000000:=by
    rw[hb,hu]
    exact hh
   exact nc2 H (h.accumulate hr g hw hv aXv) hb hu
 · have test:aP0 tKg sfr 11 4 6986000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=aP1 test hc
   have aXv:Cascade tKg sfr H.totalDegree (index H) 6986000000000000:=by
    rw[hb,hu]
    exact hh
   exact aSW H (h.accumulate hr g hw hv aXv) hb hu
 · have test:aP0 m0p sfr 5 5 6986000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=aP1 test hc
   have aXv:Cascade m0p sfr H.totalDegree (index H) 6986000000000000:=by
    rw[hb,hu]
    exact hh
   exact nWM H (h.accumulate hr g hw hv aXv) hb hu
 · have test:aP0 m0p sfr 6 5 6986000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=aP1 test hc
   have aXv:Cascade m0p sfr H.totalDegree (index H) 6986000000000000:=by
    rw[hb,hu]
    exact hh
   exact nWV H (h.accumulate hr g hw hv aXv) hb hu
 · have test:aP0 tKg sfr 12 4 6986000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=aP1 test hc
   have aXv:Cascade tKg sfr H.totalDegree (index H) 6986000000000000:=by
    rw[hb,hu]
    exact hh
   exact nc6 H (h.accumulate hr g hw hv aXv) hb hu
 · have test:aP0 tKa sfr 7 5 6986000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=aP1 test hc
   have aXv:Cascade tKa sfr H.totalDegree (index H) 6986000000000000:=by
    rw[hb,hu]
    exact hh
   exact nW4 H (h.accumulate hr g hw hv aXv) hb hu
 · have test:aP0 m0p sfr 2 5 6986000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=aP1 test hc
   have aXv:Cascade m0p sfr H.totalDegree (index H) 6986000000000000:=by
    rw[hb,hu]
    exact hh
   exact nWh H (h.accumulate hr g hw hv aXv) hb hu
 · have test:aP0 m0p sfr 3 5 6986000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=aP1 test hc
   have aXv:Cascade m0p sfr H.totalDegree (index H) 6986000000000000:=by
    rw[hb,hu]
    exact hh
   exact nWt H (h.accumulate hr g hw hv aXv) hb hu
 · have test:aP0 m0p sfr 4 5 6986000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=aP1 test hc
   have aXv:Cascade m0p sfr H.totalDegree (index H) 6986000000000000:=by
    rw[hb,hu]
    exact hh
   exact nWE H (h.accumulate hr g hw hv aXv) hb hu
 · have test:aP0 tKf sfr 11 3 6986000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=aP1 test hc
   have aXv:Cascade tKf sfr H.totalDegree (index H) 6986000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid11_3 H (h.accumulate hr g hw hv aXv) hb hu
 · have test:aP0 tKf sfr 12 3 6986000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=aP1 test hc
   have aXv:Cascade tKf sfr H.totalDegree (index H) 6986000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid12_3 H (h.accumulate hr g hw hv aXv) hb hu
 · have test:aP0 tKf sfr 13 3 6986000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=aP1 test hc
   have aXv:Cascade tKf sfr H.totalDegree (index H) 6986000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid13_3 H (h.accumulate hr g hw hv aXv) hb hu
 · have test:aP0 tKf sfr 14 3 6986000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=aP1 test hc
   have aXv:Cascade tKf sfr H.totalDegree (index H) 6986000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid14_3 H (h.accumulate hr g hw hv aXv) hb hu
 · have test:aP0 tKf sfr 15 3 6986000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=aP1 test hc
   have aXv:Cascade tKf sfr H.totalDegree (index H) 6986000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid15_3 H (h.accumulate hr g hw hv aXv) hb hu
 · have test:aP0 tKf sfr 16 3 6986000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=aP1 test hc
   have aXv:Cascade tKf sfr H.totalDegree (index H) 6986000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid16_3 H (h.accumulate hr g hw hv aXv) hb hu
 · have test:aP0 tKg sfr 13 4 6986000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=aP1 test hc
   have aXv:Cascade tKg sfr H.totalDegree (index H) 6986000000000000:=by
    rw[hb,hu]
    exact hh
   exact nc8 H (h.accumulate hr g hw hv aXv) hb hu
 · have test:aP0 tKa sfr 8 5 6986000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=aP1 test hc
   have aXv:Cascade tKa sfr H.totalDegree (index H) 6986000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid8_5 H (h.accumulate hr g hw hv aXv) hb hu
 · have test:aP0 rVw sfr 6 4 6986000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=aP1 test hc
   have aXv:Cascade rVw sfr H.totalDegree (index H) 6986000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid6_4 H (h.accumulate hr g hw hv aXv) hb hu
 · have test:aP0 rVw sfr 7 4 6986000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=aP1 test hc
   have aXv:Cascade rVw sfr H.totalDegree (index H) 6986000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid7_4 H (h.accumulate hr g hw hv aXv) hb hu
 · have test:aP0 rVw sfr 8 4 6986000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=aP1 test hc
   have aXv:Cascade rVw sfr H.totalDegree (index H) 6986000000000000:=by
    rw[hb,hu]
    exact hh
   exact nXd H (h.accumulate hr g hw hv aXv) hb hu
 · have test:aP0 tKg sfr 9 4 6986000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=aP1 test hc
   have aXv:Cascade tKg sfr H.totalDegree (index H) 6986000000000000:=by
    rw[hb,hu]
    exact hh
   exact nXm H (h.accumulate hr g hw hv aXv) hb hu
 · have test:aP0 rVw sfr 5 4 6986000000000000:=by decide+kernel
   obtain⟨hw,hv,hh⟩:=aP1 test hc
   have aXv:Cascade rVw sfr H.totalDegree (index H) 6986000000000000:=by
    rw[hb,hu]
    exact hh
   exact grid5_4 H (h.accumulate hr g hw hv aXv) hb hu
 · exact h.toRich.aPM g hr (aPt h₀)
 obtain⟨hw,hv,hh⟩:=aP1 h₁ hc
 have hrich:=h.accumulate hr g hw hv hh
 exact hrich.aPM g hr (aPt h₂)
end ce2.Raw
end
section
namespace ce2.aaq
open aaa.aeP (aB4)
open aaa.aae
open ce2.aeP ce2.Raw aae Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:aEl}
theorem aP3(ht:aQz.all aP2=true)(hw:W∈aQz):
  ∀u:ℕ,0<u→u+W.t≤40 →
   ∀hit:Bool,W.tJ6 u hit<2*(W.width u hit-1) ∧
   ce2.aae.aFb (W.width u hit) u (↑(2*(W.width u hit-1):ℕ)) (W.tJ6 u hit) hit<W.agx u:=
 fun _ hu hv=>aQa (List.all_eq_true.mp ht W hw) hu hv
end ce2.aaq
end
namespace ce2.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aaa.aeP (aB4)
open aaa.aae
open ce2.aeP ce2.Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def aOe(m s n:ℕ):=
 let j:=min n (m/s+1)
 (2*j*m-j*(j-1)*s)/2
theorem aQc(m s n:ℕ)(h:∀i:ℕ,i<n→i*s≤ m):
  (2*n*m-n*(n-1)*s)/2= ∑i∈range n,(m-i*s):=by
 have he:(∑i∈range n,(m-i*s))+(∑i∈range n,i)*s=n*m:=by
  rw[sum_mul,←sum_add_distrib]
  conv_rhs=>rw[←card_range n,←smul_eq_mul,←sum_const]
  exact sum_congr rfl (fun i hi=>Nat.sub_add_cancel (h i (mem_range.mp hi)))
 have hf:=congrArg (fun z=>z*s) (sum_range_id_mul_two n)
 have hg:2*n*m=2*(∑i∈range n,(m-i*s))+n*(n-1)*s:=by
  linarith only[he,hf]
 rw[hg,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]
theorem aQb(hs:0<s)(m n:ℕ):
  aOe m s n= ∑i∈range n,(m-i*s):=by
 let j:=min n (m/s+1)
 have he (i:ℕ):i<j↔i<n∧i*s≤ m:=by
  rw[show j=min n (m/s+1) from rfl,lt_min_iff,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hs]
 refine(aQc m s j (fun i hi=>((he i).mp hi).2)).trans ?_
 refine sum_subset (range_mono (min_le_left ..)) fun i hi hn=> ?_
 rw[mem_range] at hi hn
 rw[he] at hn
 omega
theorem aP4(f:ℕ→ℕ)(hl:l≤ m)(hm:m≤n):
  ∑i∈range n,f i=((∑i∈range l,f i)+(∑i∈range (m-l),f (l+i)))+
   ∑i∈range (n-m),f (m+i):=by
 rw[←sum_range_add,Nat.add_sub_of_le hl,←sum_range_add,Nat.add_sub_of_le hm]
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open abk.Geometry.anM
def aQf(a d n b c r:ℕ):=
 aOe (n-(b+c+r)*d) d (a+1-(b+c+r))
end
end ce2.adI
end
end
