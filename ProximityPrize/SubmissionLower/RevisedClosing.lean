import ProximityPrize.SubmissionLower.PeakBridge18
import ProximityPrize.SubmissionLower.RevisedRetain
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ahk.Certificate.a9e.Section
set_option backward.isDefEq.respectTransparency false
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo baw.nUE
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:aeP (value M)}
variable{g:a5j}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => baw.avW.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{J:Ideal R}
open f8Q a9c
variable{i j:Bin}{h e f k:ℕ}{L:aeP (value M)}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
def nVe(agx:ℚ)(N:Net Ω (Fin 5))(C:ℕ)(i:Bin)(Γ:Finset K)(cut:K→Ideal R)(count:ℚ):Prop:=
 ((kR7 N C i Γ cut).card:ℚ)≤count*scale+(nU1 N C i Γ cut+agx*scale)
variable{ls:List Bin}{limit:ℕ}
theorem Assignment.balance(sel:Assignment N C (nUZ j) g w₀ Γ cut)
  (s:idp N G C ((e:ℚ)/1000) L f ls i j)
  (hs:(nU6 M e i j).safe limit)(ok:nYe ls M e=true)
  (u:baE.gip.Agreement g w₀ Γ h)(hh:nku h)(hn:264940000000000000=Γ.card)
  {count agx:ℚ}(short:nVe agx N C i Γ cut count)
  (hp:agx≤(nU6 M e i j).nYh):
  (Γ.card:ℚ)/scale≤count+hLp Γ cut (e/1000)+(nU6 M e i j).aav ∨
   (nXF N C (nUZ j) (304/100) ∧
    (Γ.card:ℚ)/scale≤count+hLp Γ cut (e/1000)+a9c.wide (nU6 M e i j)):=by
 let d:=nU6 M e i j
 have h₁:=sel.lines s.hFy hs u hh
 have h₂:=sel.qs6 s hs ok u hh hn
 have summary (r:ℚ) (hr:d.trim≤r) (ht:nXF N C (nUZ j) (304/100)→ rRH d≤r):
   (Γ.card:ℚ)/scale≤count+hLp Γ cut (e/1000)+(d.aav-d.trim+r):=by
  have charge:=rRJ s hs ok sel u hh hn r hr ht
  have cover:=sel.cover i
  change _≤aKV d+r at charge
  rw[div_le_iff₀ Frame.gj8] at charge ⊢
  rw[add_mul,add_mul]
  unfold nVe at short
  unfold aKV at charge
  unfold Frame.aav
  change _≤(hLp Γ cut (e/1000)+d.qs0)*scale at h₂
  have hx:agx*scale≤d.nYh*scale:=mul_le_mul_of_nonneg_right hp Frame.gj8.le
  linarith only[charge,short,cover,h₁,h₂,hx]
 by_cases h₀:nXF N C (nUZ j) (304/100)
 · exact Or.inr ⟨h₀,summary _ (le_max_left _ _) (fun _=>le_rfl)⟩
 have hl:=summary d.trim le_rfl (fun ht=>(h₀ ht).elim)
 rw[sub_add_cancel] at hl
 exact Or.inl hl
structure Report(N:Net Ω (Fin 5)) (C e k:ℕ) (i j:Bin) (Γ:Finset K) (cut:K→Ideal R) where
 kept:Finset K
 sub:kept⊆kR7 N C i Γ cut
 pick:Ideal R→Dual.Family
 aDc:nVe (940/1000) N C i Γ cut (∑P∈hFt N C i kept cut,(h4y N C i (e/1000) kept cut pick P).N)
 aSW:∀a∈(ajC k i).fE9,nh2 (hFt N C i kept cut) (h4y N C i (e/1000) kept cut pick) a
 nYk:∀P∈hFt N C i kept cut, ∃x:Quote,
  x.gih (h4y N C i (e/1000) kept cut pick P)∧10000000000000000≤x.score (ajC k i)
 trim:nXF N C (nUZ j) (304/100)→ ∀a∈(ajC k i).fE9,
  a.Trim (group k i) (hFt N C i kept cut) (h4y N C i (e/1000) kept cut pick)
theorem Report.bound(r:Report N C e k i j Γ cut)(sel:Assignment N C (nUZ j) g w₀ Γ cut)
  (s:idp N G C ((e:ℚ)/1000) L f (aQ9 k) i j)
  (hs:(nU6 M e i j).safe (agx k i))(ok:check k M e=true)
  (hk:k≤4)(hw:rRM k M e=true)
  (u:baE.gip.Agreement g w₀ Γ h)(hh:nku h)(hn:264940000000000000=Γ.card):False:=by
 have ht:median<value i.stop:=lt_of_eq_of_lt
  (show median=mid by norm_num[median,mid,value,rat]) hs.2.2.1
 have keep:=sel.keep ht
 have reg:Regular N C i j g w₀ Γ r.kept cut:=
  ⟨sel,ht,r.sub.trans keep.sub,fun z hz=>keep.ok z (r.sub hz)⟩
 have hv:=ceX k hk i s.hFQ.row
 have cover:(ajC k i).Covers (hFt N C i r.kept cut) (h4y N C i (e/1000) r.kept cut r.pick):=by
  constructor
  · intro b hb
    obtain⟨n,w,ℓ,lo,hi,hg,hm,hc⟩:=r.aSW b hb
    exact Lot.nmn hg hm hc
  intro b hb
  obtain⟨x,hx,hc⟩:=r.nYk b hb
  exact Quote.charge hx hv hc
 obtain⟨hx,hq⟩:=reg.nYi s
 rw[←reg.nYg _ r.pick] at hq
 apply hn.le.not_gt
 apply atw hk s.hFQ.row s.hFQ.aTj s.hFQ.aih hs hw cover hx hq.le
 rcases sel.balance s hs ok u hh hn r.aDc
  (by unfold Frame.nYh;split<;>norm_num) with h|⟨tag,h⟩
 · exact Or.inl h
 exact Or.inr ⟨h,r.trim tag⟩
end ahk.Certificate.a9e.Section
end
noncomputable section
namespace baw.avW.Mixed.dQE
set_option backward.isDefEq.respectTransparency false
open baw.baA ahk ahk.Geo ahk.Geo.ahm.ahl
open ahk.Certificate.a9e ahk.Certificate.a9e.a9c
open ahk.Certificate.a9e.Section
open abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{g f:a5j}{w:K}{t:Finset K}{r:I→K}
variable{B V:Polynomial K}{a h m:ℕ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
def j8V:Prop:=
 ∀{g w t h m N rows i j},aeS g w t h m N rows i j →
  ∀cut,Assignment N ((ak5 h m).cost h*1000) (nUZ j) g w t cut →
  Nonempty (Report N ((ak5 h m).cost h*1000) (ak5 h m).slope (band h m) i j t cut)
theorem rRK(hcol:j8V)(c:Chord r g t B V f a w)
  (hn:264940000000000000=t.card)
  (agree:∀z∈t,178276≤(marks r (g z)).card)
  (hl:1145≤h)(hu:h≤5588)(he:(a+891≤B.natDegree∧1145≤B.natDegree+a)∧h≤B.natDegree+a∧B.natDegree≤a+h)
  (hm:m≤h)(pr:dQA.kDA g w t h m∧n8t g w t h m):False:=by
 have hd:=rrD (by omega) hu c agree he hm pr.2
 obtain⟨hk,N,L,i,j,hw,hf,hz⟩:=rrw hd
 have aCF:aeS g w t h m N L i j:=
  ⟨⟨r,B,V,f,a,c,agree,⟨⟨he.1.1,Or.inl he.1.2⟩,he.2⟩⟩,hn,by omega,hu,hm,pr,hw,hz⟩
 obtain⟨cut,sel⟩:=aCF.assignment
 obtain⟨d4M⟩:=hcol aCF cut sel
 exact d4M.bound sel hw hf (rRI h m) hk (gxr h m (by omega)) aCF.data ⟨by omega,hu⟩ hn
open baw.Lift.d3g
open abk.a5m.Orbit.mVV (mVZ mV2)
theorem j8X(hcol:j8V)(c:Chord r g t B V f a w)
  (hn:264940000000000000=t.card)
  (agree:∀z∈t,178276≤(marks r (g z)).card)
  (lo:a+891≤B.natDegree)(htop:1145≤B.natDegree+a)
  (hi:B.natDegree≤a+5588):B.natDegree+a≤1336∧801≤d3i B:=by
 by_cases far:1337≤B.natDegree+a
 · let h:=max 1337 (B.natDegree-a)
   have hl:1337≤h:=by unfold h;omega
   have hu:h≤5588:=by unfold h;omega
   have he:(a+891≤B.natDegree∧1145≤B.natDegree+a) ∧
     h≤B.natDegree+a∧B.natDegree≤a+h:=by unfold h;omega
   obtain⟨m,hm,h5,lift⟩:=kDY (h:=h) (by omega) hu c agree he
   exact(rRK hcol c hn agree (by omega) hu he hm ⟨h5,.inl hl,lift⟩).elim
 refine⟨by omega,?_⟩
 by_contra! small
 let k:=B.natDegree+a
 let n:=B.natDegree
 have hk:1145≤k:=htop
 have ht:k≤1336:=by unfold k;omega
 have ek:(a+891≤B.natDegree∧1145≤B.natDegree+a) ∧
   k≤B.natDegree+a∧B.natDegree≤a+k:=by unfold k;omega
 have hnk:n≤k:=by unfold n k;omega
 have hab:B.natDegree+k≤a+2*n:=by unfold n k;omega
 obtain⟨J,hJ,hD,hB,hroots⟩:=nhX (mVZ 0 B) n (by rw[mV2])
 obtain⟨_,_,_,_,_,_,hp,lp⟩:=nXv (h:=k) c J hJ hD hB
  (by omega) hnk (by unfold n;omega) hab (by omega)
 let l:=J.roots.toFinset.card
 let j:=n+2*l-2*k
 have htight:l≤d3i B:=by unfold l d3i;rw[hroots];exact min_le_right ..
 have hjl:j≤l:=by have:l≤n:=hp;unfold j;omega
 have hj:j+384≤k:=by unfold j;omega
 have fit:j<793:=by unfold j;omega
 have lift:∀C τ:ℕ,2*k+j≤C→ C≤τ→47284+k≤τ+2*j →
   baw.Lift.dQC g w t k τ C:=by
  intro C τ hC ht' he'
  have hcalc:n+2*l≤2*k+j:=by unfold j;omega
  exact lp C τ (by omega) (hcalc.trans hC) ht' (by change 47226+k≤τ+2*l;omega)
 have pr:dQA.kDA g w t k j:=
  dQA.Low.rRL hk ht fit hj c agree ek lift
 exact rRK (m:=j) hcol c hn agree hk (by omega) ek (by omega) ⟨pr,.inr ⟨fit,hj⟩,lift⟩
end baw.avW.Mixed.dQE
end
