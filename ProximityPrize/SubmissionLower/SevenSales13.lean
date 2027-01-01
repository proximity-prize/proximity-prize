import ProximityPrize.SubmissionLower.SevenMiddle18
import ProximityPrize.SubmissionLower.DiscNine18
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.FluxSeven18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Swell Disc18 High18 Koala73.Pivot7101
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{ν:Shape}{μ:I→ℕ}
 {b j q n d a r p w c:ℕ}
open DiscMark18 DiscDone18
def Protected(b n i j q a r p w c:ℕ):Prop:=
 (a+r+2*p)*(83849+132145)≤c ∨
 ∃a' r' p' w' c' d':ℕ,Triad18.Profile 132145 d' a' r' p' w' c' ∧
  b≤d'+n∧(a'+r'+2*p')*(83849+132145)≤c'∧w'*132145≤c' ∧
  ∃x:DiscMark18.Row,x.test b 7 (unit18*q) 1=true ∧
   ∀L h S U,i≤L→ L≤j→132145≤h→U≤262144 →
    w*h+c<(a+r+2*p)*U+w*132145 →
    (bar b n a' r' p' w' c').Pays L S→x.financed b 7 h L S U
def Ticket(b q n i j:ℕ):Prop:=
 ∃a r p w c d:ℕ,Triad18.Profile 132145 d a r p w c ∧
  b≤d+n∧w*132145≤c∧Protected b n i j q a r p w c ∧
  ∃x:MeanRow,x.check b 7 (unit18*q+1) i j (bar b n a r p w c)=true
def SpanTicket(b q n i j:ℕ):Prop:=
 ∀L,i≤L→ L≤j→ ∃i' j',i'≤L∧L≤j'∧Ticket b q n i' j'
theorem Ticket.full{i:ℕ}(h:Ticket b q n i j):SpanTicket b q n i j:=
 fun _ hi hj=>⟨_,_,hi,hj,h⟩
theorem SpanTicket.join{i f:ℕ}(h₁:SpanTicket b q n i f)
  (h₂:SpanTicket b q n (f+1) j):SpanTicket b q n i j:=by
 intro L hi hj
 by_cases h:L≤f
 · exact h₁ L hi h
 exact h₂ L (by omega) hj
theorem settle_marked(hl:Reach18.High b 7 (unit18*q) j)
  (hj:j≤(b+7)*178295)(hq₀:0<unit18*q)
  (h:∀n,3≤n→n≤7→ SpanTicket b q n (132145*b) j):Bound18 b 7 q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H g pkt r hb hu
 subst b
 obtain⟨s,hs⟩:=hl.high
 have hq:=hl.tall
 rw[←hu] at hs hq
 have ht:=Nat.le_of_lt_succ (High18.upper r.toAtom r.full g
  (pkt.widebox r.toAtom) pkt.fits r.large hq hs)
 have he:=ht.trans hj
 choose μ hm using fun i=>precision_exists r.toAtom (grid ρ i) (word ρ fam i)
 obtain⟨ν,hν,hw,hf,hn,hn',hmin⟩:=exists_minimal r.prime.ne_zero hu
 obtain⟨i,j',hlow,hhigh,a,v,p,w,c,d,hp,hd,hc,hline,x,hx⟩:=
  h _ hn hn' _ (altitude_degree 132145 r.prime.ne_zero) ht
 have hdata:=DiscDone18.fits_data ρ pkt.fits
 by_cases hok:Triad18.Line (grid ρ) (word ρ fam) 132145 a v p w c (fiber H ν)
 · have hz:=pay (E:=E) hν hw hf hu hn hmin hm hp hd hok hc
   rw[←hu] at hx he
   have hh:=quote_weight r.toAtom r.full g (pkt.widebox r.toAtom) pkt.fits he hm hx
    hlow hhigh hz
   exact(not_lt_of_ge (Nat.cast_le.mpr r.large:((unit18*q+1:ℕ):ℚ)≤_)) hh
 have hcap:=hp.constant
 rcases hline with hline | ⟨a',v',p',w',c',d',hp',hd',hline',hc',x',hx',hfin⟩
 · exact hok (hdata.lineCap (grid_inj ρ) IRSProfile.card_index
    (by omega) (by rw[zero_add];exact hline) _)
 have hcap':=hp'.constant
 have hz:=pay (E:=E) hν hw hf hu hn hmin hm hp' hd'
  (hdata.lineCap (grid_inj ρ) IRSProfile.card_index
   (by omega) (by rw[zero_add];exact hline') _) hc'
 obtain⟨Q,hQ,h₁,hcost⟩:=marked_fail hok
 rw[zero_add] at hcost
 have hminQ:=height_floor hQ.ne_zero 132145
 rw[h₁,mul_one] at hminQ
 have hfund:=hfin _ _ _ _ hlow hhigh hminQ (agree_total_le IRSProfile.card_index hQ h₁ _ _)
  hcost hz
 rw[←hu] at hx' hfund
 have hbad:=x'.linear r.toAtom r.full g pkt.fits hm hQ h₁ hq₀ hx' hfund
 exact(not_lt_of_ge hbad) r.large
end Aster71.Contact.FluxSeven18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 64000
noncomputable section
namespace Aster71.Contact.FluxSeven18
open DiscDone18 DiscMark18 Aster71.Biv Disc18 Swell High18 Reach18
private theorem nv5P:Triad18.Profile 132145 10 14 16 0 46 6457074:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨14,0,32,1,by decide+kernel⟩
 · exact⟨12,34,276,5,by decide+kernel⟩
 · exact⟨74,66,1086,17,by decide+kernel⟩
 · exact⟨13,3,227,3,by decide+kernel⟩
 · exact⟨44,19,1196,13,by decide+kernel⟩
 · exact⟨46,0,1262,13,by decide+kernel⟩
 · exact⟨27,5,1172,10,by decide+kernel⟩
 · exact⟨44,14,2532,19,by decide+kernel⟩
 · exact⟨46,0,2556,19,by decide+kernel⟩
private theorem nv5Q:Triad18.Profile 132145 10 14 16 0 46 6479820:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨14,0,32,1,by decide+kernel⟩
 · exact⟨12,34,276,5,by decide+kernel⟩
 · exact⟨74,66,1086,17,by decide+kernel⟩
 · exact⟨13,3,227,3,by decide+kernel⟩
 · exact⟨44,19,1196,13,by decide+kernel⟩
 · exact⟨46,0,1262,13,by decide+kernel⟩
 · exact⟨27,5,1172,10,by decide+kernel⟩
 · exact⟨44,14,2532,19,by decide+kernel⟩
 · exact⟨46,0,2556,19,by decide+kernel⟩
private theorem nv5U:Triad18.Profile 132145 9 10 10 5 45 6442918:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨15,0,30,1,by decide+kernel⟩
 · exact⟨5,5,50,1,by decide+kernel⟩
 · exact⟨10,5,125,2,by decide+kernel⟩
 · exact⟨5,0,70,1,by decide+kernel⟩
 · exact⟨45,0,940,11,by decide+kernel⟩
 · exact⟨45,0,1280,13,by decide+kernel⟩
 · exact⟨3,0,110,1,by decide+kernel⟩
 · exact⟨45,0,2110,17,by decide+kernel⟩
private theorem nv5V:Triad18.Profile 132145 9 10 12 4 46 6479820:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨14,0,32,1,by decide+kernel⟩
 · exact⟨4,6,52,1,by decide+kernel⟩
 · exact⟨74,66,1086,17,by decide+kernel⟩
 · exact⟨13,3,227,3,by decide+kernel⟩
 · exact⟨12,1,260,3,by decide+kernel⟩
 · exact⟨46,0,1268,13,by decide+kernel⟩
 · exact⟨102,10,3960,35,by decide+kernel⟩
 · exact⟨46,0,2104,17,by decide+kernel⟩
private theorem salesProfile18:Triad18.Profile 132145 8 9 7 7 44 6479820:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨14,1,30,1,by decide+kernel⟩
 · exact⟨7,3,47,1,by decide+kernel⟩
 · exact⟨44,0,425,7,by decide+kernel⟩
 · exact⟨44,0,653,9,by decide+kernel⟩
 · exact⟨4,0,87,1,by decide+kernel⟩
 · exact⟨44,0,1305,13,by decide+kernel⟩
 · exact⟨44,0,1685,15,by decide+kernel⟩
private theorem nv5T:Triad18.Profile 132145 7 9 7 7 44 6479820:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨14,1,30,1,by decide+kernel⟩
 · exact⟨7,3,47,1,by decide+kernel⟩
 · exact⟨44,0,425,7,by decide+kernel⟩
 · exact⟨44,0,653,9,by decide+kernel⟩
 · exact⟨4,0,87,1,by decide+kernel⟩
 · exact⟨44,0,1305,13,by decide+kernel⟩
private theorem nv5S:Triad18.Profile 132145 6 4 0 13 43 6816794:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨13,2,30,1,by decide+kernel⟩
 · exact⟨43,0,258,5,by decide+kernel⟩
 · exact⟨43,0,468,7,by decide+kernel⟩
 · exact⟨43,0,712,9,by decide+kernel⟩
 · exact⟨43,0,1032,11,by decide+kernel⟩
private theorem nna6:Ticket 13 54950 3 1717885 2751632:=by
 refine⟨14,16,0,46,6457074,10,nv5P,by decide,by decide,?_,
  ⟨7000,3570,5194,4422076077540,45869706822259⟩,by decide+kernel⟩
 refine .inr ⟨14,16,0,46,6479820,10,nv5Q,by decide,by decide,by decide,
  ⟨12000,4440,12734,4200,768420282156155,15747390941383,545379328179965⟩,by decide+kernel,?_⟩
 intro L h S U h₀ h₁ hd hu hm hs
 change 30*S+91605622≤46*L+88391160 at hs
 change 46*h+6457074<30*U+6078670 at hm
 apply funded Dp Dp
 · dsimp only[Row.budget]
   omega
 · dsimp only[Row.budget]
   omega
 · dsimp only[Row.budget]
   rw[show 12000-13=(11987:ℕ) by decide,show 4440-7=(4433:ℕ) by decide]
   rw[show massFast 12000 4440=24287863638051 by decide+kernel,
     show massFast 11987 4433=24149509152199 by decide+kernel,
     show degFast 12000 4440=169814788607098895 by decide+kernel,
     show degFast 11987 4433=168653086829140683 by decide+kernel]
   omega
private theorem nna7:Ticket 13 54950 4 1717885 2751632:=by
 refine⟨10,10,5,45,6442918,9,nv5U,by decide,by decide,?_,
  ⟨11000,5170,8159,22005829870770,247527878893661⟩,by decide+kernel⟩
 refine .inr ⟨10,12,4,46,6479820,9,nv5V,by decide,by decide,by decide,
  ⟨12000,4680,12537,3960,814640744340276,18243117843924,570949267704408⟩,by decide+kernel,?_⟩
 intro L h S U h₀ h₁ hd hu hm hs
 change 30*S+92654198≤46*L+89775660 at hs
 change 45*h+6442918<30*U+5946525 at hm
 apply funded Dp Dp
 · dsimp only[Row.budget]
   omega
 · dsimp only[Row.budget]
   omega
 · dsimp only[Row.budget]
   rw[show 12000-13=(11987:ℕ) by decide,show 4680-7=(4673:ℕ) by decide]
   rw[show massFast 12000 4680=28125814335751 by decide+kernel,
     show massFast 11987 4673=27972074027139 by decide+kernel,
     show degFast 12000 4680=198106227933212665 by decide+kernel,
     show degFast 11987 4673=196798274033483413 by decide+kernel]
   omega
private theorem nna8:Ticket 13 54950 5 1717885 2751632:=by
 refine⟨9,7,7,44,6479820,8,salesProfile18,by decide,by decide,?_,
  ⟨3200,1024,2378,56104917895,1022321304281⟩,by decide+kernel⟩
 exact .inl Dp
private theorem nna9:Ticket 13 54950 6 1717885 2751632:=by
 refine⟨9,7,7,44,6479820,7,nv5T,by decide,by decide,?_,
  ⟨3200,1216,2378,89830996989,1315166899777⟩,by decide+kernel⟩
 exact .inl Dp
private theorem nnb0:Ticket 13 54950 7 1717885 2751632:=by
 refine⟨4,0,13,43,6816794,6,nv5S,by decide,by decide,?_,
  ⟨3200,1024,2378,56281007432,1020824498385⟩,by decide+kernel⟩
 exact .inl Dp
private theorem no7w:High 13 7 54950000000000000 2751632:=by
 refine⟨by decide,by decide+kernel,[⟨6116,3596,6120,101,2753422,90104891809063⟩,⟨5570,3277,5576,92,2759394,62109083167686⟩,⟨5789,3349,5791,95,2776261,70153705705950⟩,⟨5792,3418,5823,96,2806838,73691425198145⟩,⟨4612,2772,4617,74,2872299,31069578188796⟩,⟨4388,2730,4463,72,2995664,28018281278585⟩,⟨2186,1401,2247,35,3237865,1906829804838⟩,⟨4978,3382,5240,78,3565900,62519981579654⟩],?_⟩
 decide+kernel
theorem na7l:Bound18 13 7 54950:=by
 apply settle_marked no7w Dp Dp
 intro n hn hn'
 interval_cases n
 · exact nna6.full
 · exact nna7.full
 · exact nna8.full
 · exact nna9.full
 · exact nnb0.full
end Aster71.Contact.FluxSeven18
end
end
