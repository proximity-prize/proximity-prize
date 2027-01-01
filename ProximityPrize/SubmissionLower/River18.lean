import ProximityPrize.SubmissionLower.HarvestPlus18
import ProximityPrize.SubmissionLower.Sides18
import ProximityPrize.SubmissionLower.Reach18
import ProximityPrize.SubmissionLower.Prime18
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.High18
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol Swell
open scoped Classical Pointwise
variable{b u q t S L i j n:ℕ}
def firstBar(b:ℕ):AffineBar:=⟨1,0,1,129999*b⟩
def secondBar(u:ℕ):AffineBar:=⟨132145,262144*129999*((u+2)/3),262144,0⟩
theorem both_bars
  (hb:t≤b)
  (hx:S+132145*t≤L+262144*t)
  (hy:S+262144*((u+2)/3)+2*132145*t≤2*L+262144*t):
  (firstBar b).Pays L S∧(secondBar u).Pays L S:=by
 simp only[firstBar,secondBar,AffineBar.Pays]
 constructor<;>omega
def mean_cover(b u n j:ℕ):=
 ∀L S t,132145*b≤L→ L≤j→(u+2)/3≤t→t≤b →
  S+132145*t≤L+262144*t →
  S+262144*((u+2)/3)+2*132145*t≤2*L+262144*t →
  ∃(x:MeanRow) (z:AffineBar) (i r:ℕ),x.check b u n i r z=true∧i≤L∧L≤r∧z.Pays L S
theorem mean_pair{x y:MeanRow}
  (hl:x.check b u n (132145*b) i (secondBar u)=true)
  (hr:y.check b u n (i+1) j (firstBar b)=true):mean_cover b u n j:=by
 intro L S t hL hj _ hb hx hy
 obtain⟨ha,hc⟩:=both_bars hb hx hy
 by_cases he:L≤ i
 · exact⟨_,_,_,_,hl,hL,he,hc⟩
 exact⟨_,_,_,_,hr,by omega,hj,ha⟩
theorem mean_result(hl:Reach18.High b u (unit18*q) j)
  (hu:u=6∨u=7)(hj:j≤(b+u)*178295)
  (hx:mean_cover b u (unit18*q+1) j):Bound18 b u q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H g p r hb hi
 subst b u
 obtain⟨_,_,_,_,_,c,h₁,h₂⟩:=p.chord
 obtain⟨_,_,hτ⟩:=nau9 ρ c h₁ h₂
 have hfit:Contact.Fits fam 132145:=fun z hz=>
  (hτ.fits z hz).trans (by have:=hτ.tight;omega)
 obtain⟨xs,hs⟩:=hl.high
 have hr:=Nat.le_of_lt_succ (upper r.toAtom r.full g (p.widebox r.toAtom) hfit r.large hl.tall hs)
 choose μ hμ using fun i=>precision_exists r.toAtom (grid ρ i) (word ρ fam i)
 obtain⟨t,ht,ht',h₃,h₄⟩:=
  Harvest.nes3 hu rfl r.prime.ne_zero (grid_inj ρ) IRSProfile.card_index hμ 132145
 obtain⟨x,z,i,l,htest,hlo,hhi,hz⟩:=
  hx _ _ _ (altitude_degree 132145 r.prime.ne_zero) hr ht ht' h₃ h₄
 have hm:=quote_weight r.toAtom r.full g (p.widebox r.toAtom) hfit (hr.trans hj)
  hμ htest hlo hhi hz
 exact hm.not_ge (by exact_mod_cast r.large)
end Aster71.Contact.High18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 60000
noncomputable section
namespace Aster71.Swell.Flux18
open Contact
open Reach18 Contact.High18
private theorem no9L:High 2 6 54600000000000000 1404366:=by
 refine⟨by decide,by decide+kernel,[⟨15628,6628,11584,0,1426360,1292371832679024⟩],?_⟩
 decide+kernel
theorem nc7F:Bound18 2 6 54600:=
 mean_result no9L (by decide) (by decide)
  (mean_pair (i:=1030895) (x:=⟨1900,627,1415,7611105543,114812912980⟩) (y:=⟨1900,627,1415,7631240927,114732369098⟩)
   Kq Kq)
private theorem npa7:High 3 6 54600000000000000 1581326:=by
 refine⟨by decide,by decide+kernel,[⟨14636,6569,10849,0,1604655,1170234579740284⟩],?_⟩
 decide+kernel
theorem nc7G:Bound18 3 6 54600:=
 mean_result npa7 (by decide) (by decide)
  (mean_pair (i:=1031505) (x:=⟨1900,627,1415,7611053149,114814981965⟩) (y:=⟨1900,627,1415,7617764955,114781422935⟩)
   Kq Kq)
/- The upper bounds on the sum of contact precisions also apply to
   degrees three and four at index seven. A single row in each case pays
   both sides of the split. -/
private theorem high3_7:High 3 7 54950000000000000 1756818:=by
 refine⟨by decide,by decide+kernel,[⟨9108,3992,6752,0,1782950,191023043768453⟩],?_⟩
 decide+kernel
theorem nc7H : Bound18 3 7 54950 :=
 mean_result high3_7 (by decide) (by decide)
  (mean_pair (i:=1182867)
    (x:=⟨1900,874,1416,18458316035,215854262002⟩)
    (y:=⟨1900,874,1416,18458316035,215854262002⟩) Kq Kq)
private theorem high4_7 : High 4 7 54950000000000000 1933126 := by
  refine ⟨by decide,by decide +kernel,[⟨8580,3963,6361,0,1961245,174411077261709⟩],?_⟩
  decide +kernel
theorem nc7J : Bound18 4 7 54950 :=
 mean_result high4_7 (by decide) (by decide)
  (mean_pair (i:=1200000)
    (x:=⟨1900,627,1417,7611011034,134170373842⟩)
    (y:=⟨1900,627,1417,7611011034,134170373842⟩) Kq Kq)
private theorem npb9:High 5 7 54950000000000000 2107804:=by
 refine⟨by decide,by decide+kernel,[⟨7990,3981,5924,0,2139540,159455487228341⟩],?_⟩
 decide+kernel
theorem nc7L:Bound18 5 7 54950:=
 mean_result npb9 (by decide) (by decide)
  (mean_pair (i:=1513804) (x:=⟨1900,627,1417,7570893341,134392980121⟩) (y:=⟨1900,627,1417,7577572699,134339545257⟩)
   Kq Kq)
end Aster71.Swell.Flux18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
namespace Aster71.Swell.River18
open Contact
def prices:List (ℕ×ℕ×ℕ):=[(2,6,54600),(3,6,54600),(4,7,54950),(5,7,54950)]
theorem settled:Settled18 prices:=
 naa1 Flux18.nc7F (naa1 Flux18.nc7G (naa1 Flux18.nc7J
  (naa1 Flux18.nc7L nae2)))
end Aster71.Swell.River18
end
