import ProximityPrize.SubmissionLower.LineResult18
set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.Angular18
open Finset Module Biv Contact Census Plane Pool Deck Gauge MvPolynomial Koala73.Geometry Koala73.Loom
open Banner Raw Divisor18
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ₀:Derivation ℤ Φ Φ}
 {a b u w n i p l j m e c d q r k:ℕ}{f h:Polynomial Φ}{V:Submodule E (Polynomial Φ)}
 {o:Tiers}{row:Lane18}
def worst(lo:ℕ)(f:ℕ→ℕ):ℕ→ℕ
 | 0=>f lo
 | n+1=>max (worst lo f n) (f (lo+n+1))
theorem worst_le{f:ℕ→ℕ}(hn:i≤j)(hh:j≤q):f j≤worst i f (q-i):=by
 have h (n:ℕ) (hij:j≤ i+n):f j≤worst i f n:=by
  induction n with
  | zero=>rw[show j=i by omega,worst]
  | succ n ih=>
   rw[worst]
   rcases le_or_gt j (i+n) with h'|h'
   · exact le_max_of_le_left (ih h')
   exact le_max_of_le_right (le_of_eq (congrArg f (by omega)))
 exact h _ (by omega)
def stop(w u q r k:ℕ):=min (w-u) ((6*r*(k+1)-1)/q)
def cut(a w b u q r k:ℕ):=
 let n:=stop w u q r k
 if q<n then prefixMass a w n-prefixMass (a-b) (w-u) (n-q) else 0
def due(a w b u q r l k:ℕ):=
 (l-k)*(massFast a w-massFast (a-b) (w-u)-cut a w b u q r k)
def many(d u w k:ℕ):=if 6<d∧u*w<d*(k+1) then 2 else 1
def limit(d q c a w b u l k:ℕ):=
 let x:=many d u w k
 min (worst 6 (fun j=>due a w b u j x l k) (q-6))
   (worst 4 (fun j=>Angle18.left a w b u j x l k) (c-4))
def last(d q u w:ℕ):=
 if 6<d then max (q*w/12) (min (q*w/6) (u*w/d)) else q*w/6
def test(o:Tiers)(row:Lane18)(d c b u a w l e p:ℕ):Bool:=
 decide (0<e∧12*b*a<2130706433∧l<4000000) &&
 Ledger18.test o (Lane18.nodeTest row b u a w l e p)
  (limit d row.q c a w b u l) (Direct18.initial a w b u l) l (last d row.q u w)
theorem last_lt(d q u w:ℕ):
  q*w<6*many d u w (last d q u w)*(last d q u w+1):=by
 by_cases hd:6<d
 · rw[last,if_pos hd,many]
   split
   · omega
   · rename_i h
     have hi:max (q*w/12) (min (q*w/6) (u*w/d))+1≤u*w/d:=
      (Nat.le_div_iff_mul_le (by omega:0<d)).mpr (by rw[mul_comm];omega)
     omega
 rw[last,if_neg hd,many,if_neg (fun h=>hd h.1)]
 omega
theorem positive(d u w k:ℕ):0<many d u w k:=by unfold many;split<;>decide
theorem cut_le(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ha:w≤a)(hw:w-idx H≤a-H.totalDegree):
  cut a w H.totalDegree (idx H) (width H) r k ≤
   finrank E (tailView φ a w (stop w (idx H) (width H) r k+1)):=by
 unfold cut
 dsimp only
 split
 · rename_i hq
   have hle:stop w (idx H) (width H) r k≤w-idx H:=min_le_left ..
   have h:=tail_rank_sum hp hh hb hu (stop w (idx H) (width H) r k+1)
   rw[show stop w (idx H) (width H) r k+1-width H =
      stop w (idx H) (width H) r k-width H+1 by omega,
     prefix_eq ha (by omega) (by omega),prefix_eq hw (by omega) (by omega)] at h
   omega
 exact Nat.zero_le _
theorem ordinary_due[Infinite E][CharP Φ p](hk:0<k)(hl:l<p)(hr:0<r)
  (hp:principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ha:w≤a)
  (hw:w-idx H≤a-H.totalDegree)(hv:V≤roof φ l a w (w+1))
  (hwit:∀P∈V,P≠0→ Witness φ r k P):
  finrank E V≤due a w H.totalDegree (idx H) (width H) r l k:=by
 have hle:stop w (idx H) (width H) r k≤w:=(min_le_left ..).trans (Nat.sub_le ..)
 have hs:width H*stop w (idx H) (width H) r k<6*r*(k+1):=by
  have h:=Nat.mul_le_mul_left (width H)
   (show stop w (idx H) (width H) r k≤(6*r*(k+1)-1)/width H from min_le_right ..)
  have h':=h.trans (Nat.mul_div_le _ _)
  have:0<6*r*(k+1):=by positivity
  omega
 refine(Divisor18.ordinary hk hl hp hφ hn hle hs hv hwit).trans ?_
 rw[due,Angle18.rank_main hp hh hb hu ha hw]
 exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (cut_le hp hh hb hu ha hw) _)
theorem dual[Infinite E][CharP Φ p](hk:0<k)(hl:l<p)
  (hp:principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ha:w≤a)
  (hw:w-idx H≤a-H.totalDegree)(hv:V≤roof φ l a w (w+1))
  (hwit:∀P∈V,P≠0→ Witness φ (many d (idx H) w k) k P)
  (hq:6≤width H)(hQ:width H≤q)(hc:4≤Angle18.width H)(hC:Angle18.width H≤c):
  finrank E V≤limit d q c a w H.totalDegree (idx H) l k:=by
 unfold limit
 have hr:=positive d (idx H) w k
 refine le_min ?_ ?_
 · exact(ordinary_due hk hl hr hp hφ hn hh hb hu ha hw hv hwit).trans (worst_le (f:=fun j=>due a w H.totalDegree (idx H) j (many d (idx H) w k) l k) hq hQ)
 exact(Divisor18.angle hk hl hr hp hφ hn hh hb hu ha hw hv hwit).trans (worst_le (f:=fun j=>Angle18.left a w H.totalDegree (idx H) j (many d (idx H) w k) l k) hc hC)
theorem endpoint(hp:principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hQ:width H≤q)(hr:h∈roof φ l a w (w+1))(hh:h≠0):
  ¬Witness φ (many d u w (last d q u w)) (last d q u w) h:=by
 rintro ⟨f,hf,hd,i,hx,v,hi⟩
 have hc:Plane.Cut φ 2 Banner.scale (Banner.width H):=
  make_cut (by decide) (by decide) (by decide) (cap_equiv.mp le_rfl)
   ((hp H).mpr (dvd_refl _)) hn
 have hw:=hc.width_bound hφ (ribbon_factor hφ hh hf (last_cap hr) i) (trans_block hx hi)
 change many _ _ _ _*copies h f*(2*3)≤_ at hw
 apply(last_lt d q u w).not_ge
 exact(Nat.mul_le_mul_left _ hd).trans
  ((le_of_eq (by ring)).trans (hw.trans (Nat.mul_le_mul_right w hQ)))
end Aster71.Swell.Angular18
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.Angular18
open Finset Module Biv Contact Census Plane Pool Deck Gauge MvPolynomial Koala73.Geometry Koala73.Loom
open Banner Raw Divisor18
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{P₀:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ₀:Derivation ℤ Φ Φ}
 {a b u w n i p l j m e c d:ℕ}{f h:Polynomial Φ}{V:Submodule E (Polynomial Φ)}
 {o:Tiers}{row:Lane18}
def Stronger(φ:MvPolynomial Coord E →ₐ[E] Φ)(δ₀:Derivation ℤ Φ Φ)(b u d:ℕ):=
 ∀{a w l i:ℕ} {h:Polynomial Φ},0< i→12*b*a<2130706433→l<4000000 →
  u*w<d*(i+1)→h∈roof φ l a w (w+1)→h≠0→ ¬Guarded E δ₀ h i →
  Witness φ 2 i h
structure Fits(φ:MvPolynomial Coord E →ₐ[E] Φ) (P₀:MvPolynomial Coord E)
  (δ₀:Derivation ℤ Φ Φ)(q c d:ℕ):Prop where
 low:6≤width P₀
 high:width P₀≤q
 lower:4≤Angle18.width P₀
 upper:Angle18.width P₀≤c
 extra:6<d→ Stronger φ δ₀ P₀.totalDegree (idx P₀) d
variable{q:ℕ}
theorem Fits.of_degree(hd:P₀.degreeOf 3=2)(hq:width P₀≤q)
  (hc:Angle18.width P₀≤c)
  (he:6<d→ Stronger φ δ₀ P₀.totalDegree (idx P₀) d):
  Fits φ P₀ δ₀ q c d:=by
 obtain⟨hw,hb⟩:=Angle18.width_band hd
 exact⟨by omega,hq,hw,hc,he⟩
theorem Fits.short(hd:P₀.degreeOf 3=2)(hq:width P₀≤q)(hc:Angle18.width P₀≤c):
  Fits φ P₀ δ₀ q c 6:=Fits.of_degree hd hq hc (fun h=>by omega)
theorem Fits.regular(hd:P₀.degreeOf 3=2)(hq:width P₀≤q)
  (hn:∀ν∈P₀.support,ν 3=2→ν 2=0)
  (he:6<d→ Stronger φ δ₀ P₀.totalDegree (idx P₀) d):
  Fits φ P₀ δ₀ q (max 4 ((q+1)/2)) d:=
 Fits.of_degree hd hq ((Angle18.width_range hd hn).2.trans (by omega)) he
theorem detect[Infinite E][CharP Φ 2130706433]
  (hφ:principal φ P₀)(hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 P₀)≠0)(hd:Follows φ P₀ d₀ δ₀)
  (hv:P₀.totalDegree<2130706433)(hfit:Fits φ P₀ δ₀ q c d)
  (hi:0< i)(hc:12*P₀.totalDegree*a<2130706433)(hl:l<4000000)
  (h₀:h∈roof φ l a w (w+1))(hne:h≠0)(hbad:¬Guarded E δ₀ h i):
  Witness φ (many d (idx P₀) w i) i h:=by
 unfold many
 split
 · rename_i he
   exact hfit.extra he.1 hi hc hl he.2 h₀ hne hbad
 rw[mul_assoc] at hc
 exact Divisor18.witness hφ hr hn hd hv (by omega) (single φ δ₀) hne h₀ hbad
theorem stronger_of_multiple[Infinite E][CharP Φ 2130706433]
  (hφ:principal φ P₀)(hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 P₀)≠0)(hd:Follows φ P₀ d₀ δ₀)
  (hv:P₀.totalDegree<2130706433)(hm:Plane.Multiplicity φ δ₀ 2):
  Stronger φ δ₀ P₀.totalDegree (idx P₀) d:=by
 intro a w l i h _ hc _ _ h₀ hne hbad
 rw[mul_assoc] at hc
 exact Divisor18.witness hφ hr hn hd hv (by omega) hm hne h₀ hbad
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][Infinite E][CharP Φ 2130706433]
 {R H:Form k}{D:Polynomial k}{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
 {π:Labels k →ₗ[k] Labels k}{δ:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem interpolate(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hp:∀P∈rack k l a w,π P∈rack k l a w)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))(hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0)(hd:Follows φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)
  (hfit:Fits φ (toE H) δ₀ row.q c d)(hcheck:test o row d c H.totalDegree (Raw.index H) a w l e p=true)
  (hM:Funding H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ o.cap):
  ∃i y,Lane18.nodeTest row H.totalDegree (Raw.index H) a w l e p i y=true ∧
   ∃h∈towerSpace φ pin msg (fun i=>m-e*μ i) H D π l a w (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) y,
   h∈roof φ l a w (w+1)∧h≠0∧Guarded E δ₀ h i:=by
 have h₁:=archive_surplus hh hD hM.large hM.small hM.labels hp hf hc hM.meter hM.whole hM.extra
 have hne:(toE H)≠0:=base_ne hh.prime.ne_zero
 have h₂:(toE H).totalDegree≤a:=(base_degree _).le.trans hM.meter.size
 have h₃:idx (toE H)≤w:=(base_index _).le.trans hM.meter.width
 have h₄:w-idx (toE H)≤a-(toE H).totalDegree:=by rw[base_degree,base_index];exact hM.small
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hcheck
 obtain⟨⟨he,hc',hl⟩,hcheck⟩:=hcheck
 have hsm:12*(toE H).totalDegree*a<2130706433:=by rwa[base_degree]
 have htest:Lane18.nodeTest row H.totalDegree (Raw.index H) a w l e p
   (last d row.q (Raw.index H) w) o.z=true:=by
  have htest:=hcheck
  simp only[Ledger18.test,Bool.and_eq_true] at htest
  exact htest.1.1
 have hpos:0<last d row.q (Raw.index H) w:=by
  simp only[Lane18.nodeTest,Bool.and_eq_true,decide_eq_true_eq] at htest
  exact htest.1.1.1
 refine Ledger18.sieve (Q:=roof φ l a w (w+1)) (P:=fun i h=>Guarded E δ₀ h i)
  (project_faithful hφ hh) archive_le (fun P hP=>project_cap φ (physically_le (archive_le hP)))
  ?_ hcheck ?_ ?_ h₁
 · rw[roof,palette_dim,Angle18.rank_main hφ hne h₂ h₃ hM.large h₄,base_degree,base_index]
   exact le_rfl
 · intro i y hnode S hs hbad
   have hi:0< i:=by
    simp only[Lane18.nodeTest,Bool.and_eq_true,decide_eq_true_eq] at hnode
    exact hnode.1.1.1
   have hx:=dual hi (hl.trans (by decide:4000000<2130706433)) hφ hr hn hne h₂ h₃
    hM.large h₄ hs (fun v hv' hz=>detect hφ hr hn hd hv hfit hi hsm hl (hs hv') hz (hbad v hv' hz))
    hfit.low hfit.high hfit.lower hfit.upper
   rwa[base_degree,base_index] at hx
 intro h h₀ hz
 by_contra hbad
 have hh:=detect hφ hr hn hd hv hfit hpos hsm hl h₀ hz hbad
 rw[base_index] at hh
 exact endpoint hφ hr hn hfit.high h₀ hz hh
end Aster71.Swell.Angular18
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable{I₀:Finset K}{row:Lane18}{loss:ℕ}{o:Tiers}
namespace Angular18
private def aMoments(q r:ℕ):ℕ×ℕ:=
 let a:=Nat.div (Nat.mul (Nat.mul (Nat.add q 5) (Nat.add q 6)) (Nat.add q 7)) 6
 let b:=Nat.div (Nat.mul (Nat.mul (Nat.add q 4) (Nat.add q 5)) (Nat.add q 6)) 6
 let c:=Nat.div (Nat.mul (Nat.mul (Nat.add q 3) (Nat.add q 4)) (Nat.add q 5)) 6
 let d:=Nat.div (Nat.mul (Nat.mul (Nat.mul (Nat.add q 5) (Nat.add q 6)) (Nat.add q 7)) (Nat.add q 8)) 24
 let e:=Nat.div (Nat.mul (Nat.mul (Nat.mul (Nat.add q 4) (Nat.add q 5)) (Nat.add q 6)) (Nat.add q 7)) 24
 let f:=Nat.div (Nat.mul (Nat.mul (Nat.mul (Nat.add q 3) (Nat.add q 4)) (Nat.add q 5)) (Nat.add q 6)) 24
 let g:=Nat.div (Nat.mul (Nat.mul (Nat.mul (Nat.add q 2) (Nat.add q 3)) (Nat.add q 4)) (Nat.add q 5)) 24
 match r with
 | 0=>(Nat.add (Nat.mul a 1) (Nat.add (Nat.mul b 19) (Nat.mul c 16)),Nat.add (Nat.mul d 0) (Nat.add (Nat.mul e 65) (Nat.add (Nat.mul f 245) (Nat.mul g 86))))
 | 1=>(Nat.add (Nat.mul a 2) (Nat.add (Nat.mul b 23) (Nat.mul c 11)),Nat.add (Nat.mul d 1) (Nat.add (Nat.mul e 97) (Nat.add (Nat.mul f 244) (Nat.mul g 54))))
 | 2=>(Nat.add (Nat.mul a 4) (Nat.add (Nat.mul b 25) (Nat.mul c 7)),Nat.add (Nat.mul d 4) (Nat.add (Nat.mul e 134) (Nat.add (Nat.mul f 227) (Nat.mul g 31))))
 | 3=>(Nat.add (Nat.mul a 7) (Nat.add (Nat.mul b 25) (Nat.mul c 4)),Nat.add (Nat.mul d 10) (Nat.add (Nat.mul e 173) (Nat.add (Nat.mul f 197) (Nat.mul g 16))))
 | 4=>(Nat.add (Nat.mul a 11) (Nat.add (Nat.mul b 23) (Nat.mul c 2)),Nat.add (Nat.mul d 21) (Nat.add (Nat.mul e 208) (Nat.add (Nat.mul f 160) (Nat.mul g 7))))
 | _=>(Nat.add (Nat.mul a 16) (Nat.add (Nat.mul b 19) (Nat.mul c 1)),Nat.add (Nat.mul d 38) (Nat.add (Nat.mul e 236) (Nat.add (Nat.mul f 119) (Nat.mul g 3))))
private def aMom(w:ℕ):ℕ×ℕ:=
 bif Nat.ble 4 (Nat.div w 6) then aMoments (Nat.sub (Nat.div w 6) 4) (Nat.mod w 6) else (Biv.momentN 0 w,Biv.momentN 1 w)
private theorem aMom_eq(w:ℕ):aMom w=(Biv.momentN 0 w,Biv.momentN 1 w):=by
 unfold aMom
 by_cases hn:4≤w/6
 · rw[show Nat.ble 4 (Nat.div w 6) = true from Nat.ble_eq.mpr hn, cond_true]
   obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le' hn
   have hr:=Nat.mod_lt w (by decide:0<6)
   unfold Biv.momentN
   rw[show Nat.div w 6 = w/6 from rfl, hq, show Nat.sub (q + 4) 4 = q from Nat.add_sub_cancel q 4]
   change aMoments q (w % 6) = _
   generalize w%6=r at *
   interval_cases r<;>rfl
 · have hf:Nat.ble 4 (Nat.div w 6)=false:=by rw[Bool.eq_false_iff];intro hx;exact hn (Nat.ble_eq.mp hx)
   rw[hf,cond_false]
private def aBox(a w:ℕ):=match aMom w with | (t1,t2)=>Nat.sub (Nat.mul (Nat.add a 1) t1) t2
private theorem aBox_eq(a w:ℕ):aBox a w=Biv.massFast a w:=by unfold aBox;rw[aMom_eq];rfl
private def aPref(a w j:ℕ):=
 Lane18.atom (Nat.sub w j) fun d=>
 Lane18.atom (Nat.sub a d) fun ad=>
 match aMom j with
 | (m0,m1)=>match aMom (Nat.sub j 1) with
  | (n0,n1)=>
   Nat.div (Nat.sub (Nat.add (Nat.mul 2 (Nat.sub (Nat.mul (Nat.add ad 1) m0) m1))
     (Nat.mul d (Nat.add (Nat.sub (Nat.mul (Nat.add a 1) m0) m1) (Nat.sub (Nat.mul (Nat.add (Nat.add ad 1) 1) m0) m1))))
    (Nat.mul d (Nat.add (Nat.sub (Nat.mul (Nat.add (Nat.sub a 1) 1) n0) n1) (Nat.sub (Nat.mul (Nat.add ad 1) n0) n1)))) 2
private theorem aPref_eq(a w j:ℕ):aPref a w j=prefixMass a w j:=by
 unfold aPref prefixMass Biv.massFast
 repeat rw[Lane18.atom_eq]
 rw[aMom_eq,aMom_eq];rfl
private def cutF(a w b u q r k:ℕ):=
 Lane18.atom (stop w u q r k) fun n=>
 bif Nat.blt q n then Nat.sub (aPref a w n) (aPref (Nat.sub a b) (Nat.sub w u) (Nat.sub n q)) else 0
private theorem cutF_eq(a w b u q r k:ℕ):cutF a w b u q r k=cut a w b u q r k:=by
 unfold cutF cut;rw[Lane18.atom_eq]
 by_cases h:q<stop w u q r k
 · rw[Nat.blt_eq.mpr h,if_pos h,cond_true,aPref_eq,aPref_eq];rfl
 · have hf:Nat.blt q (stop w u q r k)=false:=by rw[Bool.eq_false_iff];intro hx;exact h (Nat.blt_eq.mp hx)
   rw[hf,if_neg h,cond_false]
private def minFA(a b:ℕ):ℕ:=Lane18.atom a fun a=>Lane18.atom b fun b=>bif Nat.ble a b then a else b
private def maxFA(a b:ℕ):ℕ:=Lane18.atom a fun a=>Lane18.atom b fun b=>bif Nat.ble a b then b else a
private theorem minFA_eq(a b:ℕ):minFA a b=min a b:=by
 unfold minFA;repeat rw[Lane18.atom_eq]
 by_cases h:a≤b
 · rw[Nat.ble_eq.mpr h,min_eq_left h];rfl
 · have hf:Nat.ble a b=false:=by cases hq:Nat.ble a b;rfl;exact absurd (Nat.ble_eq.mp hq) h
   rw[hf,min_eq_right (Nat.le_of_not_ge h)];rfl
private theorem maxFA_eq(a b:ℕ):maxFA a b=max a b:=by
 unfold maxFA;repeat rw[Lane18.atom_eq]
 by_cases h:a≤b
 · rw[Nat.ble_eq.mpr h,max_eq_right h];rfl
 · have hf:Nat.ble a b=false:=by cases hq:Nat.ble a b;rfl;exact absurd (Nat.ble_eq.mp hq) h
   rw[hf,max_eq_left (Nat.le_of_not_ge h)];rfl
private def worstF(lo:ℕ)(f:ℕ→ℕ):ℕ→ℕ
 | 0=>f lo
 | n+1=>maxFA (worstF lo f n) (f (Nat.add (Nat.add lo n) 1))
private theorem worstF_eq(lo:ℕ)(f:ℕ→ℕ)(n:ℕ):worstF lo f n=worst lo f n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>unfold worstF worst;rw[maxFA_eq,ih];rfl
private def limitF(base d q c a w b u l k:ℕ):=
 Lane18.atom (many d u w k) fun x=>
 Lane18.atom (Nat.sub l k) fun lk=>
 minFA (worstF 6 (fun j=>Nat.mul lk (Nat.sub base (cutF a w b u j x k))) (Nat.sub q 6))
   (worstF 4 (fun j=>Nat.mul lk (Nat.sub base (Angle18.drop a w b u j x k))) (Nat.sub c 4))
private theorem limitF_eq(d q c a w b u l k:ℕ):
  limitF (Nat.sub (aBox a w) (aBox (Nat.sub a b) (Nat.sub w u))) d q c a w b u l k=limit d q c a w b u l k:=by
 unfold limitF limit;repeat rw[Lane18.atom_eq]
 rw[minFA_eq,worstF_eq,worstF_eq,aBox_eq,aBox_eq]
 apply congrArg₂ min
 · congr 1;funext j;unfold due;rw[cutF_eq];rfl
 · rfl
private def testF(o:Tiers)(row:Lane18)(d c b u a w l e p:ℕ):Bool:=
 Nat.blt 0 e && Nat.blt (Nat.mul (Nat.mul 12 b) a) 2130706433 && Nat.blt l 4000000 &&
 Lane18.atom (Nat.sub (aBox a w) (aBox (Nat.sub a b) (Nat.sub w u))) fun base =>
 Lane18.atom (Lane18.both row b u a w l) fun m =>
 Lane18.atom (Lane18.drift row b u l) fun n =>
 Lane18.atom (Nat.mul 1074 (Nat.add m n)) fun mn =>
 Lane18.atom (Nat.mul (Nat.mul (Nat.mul 39 1074) m) 47224) fun m1 =>
 Lane18.atom (Nat.mul (Nat.mul 39 1074) (Nat.mul m row.hazard)) fun m2 =>
 Ledger18.testFast o (Lane18.fastNode mn n m1 m2 e p l)
  (limitF base d row.q c a w b u l) (Nat.mul (Nat.add l 1) base) l (last d row.q u w)
private theorem testF_eq(o:Tiers)(row:Lane18)(d c b u a w l e p:ℕ):
  testF o row d c b u a w l e p = test o row d c b u a w l e p := by
 unfold testF test
 repeat rw [Lane18.atom_eq]
 have h0 : (Nat.blt 0 e && Nat.blt (Nat.mul (Nat.mul 12 b) a) 2130706433 && Nat.blt l 4000000) =
   decide (0<e∧12*b*a<2130706433∧l<4000000) := by
  apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq, and_assoc]; rfl
 have hN : Lane18.fastNode (Nat.mul 1074 (Nat.add (Lane18.both row b u a w l) (Lane18.drift row b u l)))
   (Lane18.drift row b u l) (Nat.mul (Nat.mul (Nat.mul 39 1074) (Lane18.both row b u a w l)) 47224)
   (Nat.mul (Nat.mul 39 1074) (Nat.mul (Lane18.both row b u a w l) row.hazard)) e p l =
   Lane18.nodeTest row b u a w l e p := by
  funext k y; exact Lane18.fastNode_eq row b u a w l e p k y
 have hL : limitF (Nat.sub (aBox a w) (aBox (Nat.sub a b) (Nat.sub w u))) d row.q c a w b u l =
   limit d row.q c a w b u l := by funext k; exact limitF_eq d row.q c a w b u l k
 have hI : Nat.mul (Nat.add l 1) (Nat.sub (aBox a w) (aBox (Nat.sub a b) (Nat.sub w u))) = Direct18.initial a w b u l := by
  unfold Direct18.initial; rw [aBox_eq, aBox_eq]; rfl
 rw [Ledger18.testFast_eq, h0, hN, hL, hI]
def passes(d c b u p i:ℕ)(row:Lane18)(z:Window18):Bool:=
 decide (z.a≤z.l) && z.block.na2k b u z.a z.w z.l z.tier.cap i &&
  testF z.tier row d c b u z.a z.w z.l z.block.scale p
def ready(d c b u p j:ℕ)(row:Lane18):ℕ→ List Window18→Bool
 | i,[]=>decide (j< i)
 | i,z::zs=>passes d c b u p i row z && ready d c b u p j row (z.block.top+1) zs
structure Fund(d c b u p i j:ℕ) (row:Lane18):Prop where
 get:∀L h,953≤h→h≤1074→i≤L→ L≤j→(131071+h)*b≤L →
  ∃(a w l m e δ:ℕ) (o:Tiers),test o row d c b u a w l e p=true ∧
   Biv.allowed (131071+h) L m e∧Funding b u L h l a w m e δ o.cap
theorem ready_sound{zs:List Window18}(h:ready d c b u p j row i zs=true):
  Fund d c b u p i j row:=by
 induction zs generalizing i with
 | nil=>
  rw[ready,decide_eq_true_eq] at h
  exact⟨fun L _ _ _ hi hj=>by omega⟩
 | cons z zs ih=>
  simp only[ready,passes,Bool.and_eq_true,decide_eq_true_eq] at h
  refine⟨fun L h₀ hf hg hi hj hd=> ?_⟩
  by_cases he:L≤z.block.top
  · obtain⟨ha,hm⟩:=coupon18 h.1.1.1 h.1.1.2 hf hg hi he hd
    exact⟨_,_,_,_,_,_,_,(testF_eq ..).symm.trans h.1.2,ha,hm⟩
  exact(ih h.2).get L h₀ hf hg (Nat.lt_of_not_ge he) hj hd
structure Supply(d c b u n L:ℕ) (row:Lane18):Prop where
 ok:Lane18.Allowed b u row
 proof:∃p,Grant18 b u n p 0∧Fund d c b u p (132024*b) L row
def Plan(b u n j q c d s t:ℕ):Prop:=
 ∃row:Lane18,Supply d c b u n j row ∧
  row.hazard=2∧row.q=q∧row.s=s∧row.t=t
end Angular18
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable{I₀:Finset K}{row:Lane18}{loss:ℕ}{o:Tiers}
namespace Angular18
open Deck
variable{δ₀:Derivation ℤ Φ Φ}
theorem forbid
  (τ:JetTrace18 ρ fam D S)
  (hA:Atom R H)(h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:MidConcrete k fam jets)(hR:ShortEq k (toE H))
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hs:I₀⊆hits fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hd:Follows φ (toE H) g.d δ₀)
  (hrun:Runs18 (toE H) g.d jets I₀ row.s row.t)
  (hdg:(toE H).degreeOf 3=2)(hhz:row.hazard=2)
  (hfit:Angular18.Fits φ (toE H) δ₀ row.q c d)
  (ok:Lane18.Allowed H.totalDegree (Raw.index H) row)
  (hcost:1000000*((p:ℚ)+4)<I₀.card)
  (hp:test o row d c H.totalDegree (Raw.index H) a w l e p=true)
  (ha:Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
  (hf₀:Funding H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ o.cap):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 choose μ hμ using fun i=>precision_exists hA (grid ρ i) (word ρ fam i)
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  partial_out h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt (by decide))
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=Angular18.interpolate hA τ.positive (S.stable (l:=l))
  hμ IRSProfile.card_index hφ hf hsep hd hb hfit hp hf₀
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine Direct18.reject (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd hcost hr hne hg hp.1.1 hp.1.2.2 hnode τ.tight ?_
 intro z hz i' j' h1 h2
 have hvis:z∈visible (toE H) (toE (1:Form k)) jets (hits fam jets H):=by
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs hz,he z hz⟩,by simp⟩
 have hx:altitude (131071+D.natDegree) (1:Form k)=0:=by
  simp[Raw.altitude,weightedTotalDegree,support_one,Finsupp.weight_apply]
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg
 exact τ.naK2 (.inr ⟨hhz,by omega⟩) hμ (fun i=>naL1 _ _) hφ
  (by rw[hx,add_zero];exact ha) (by rw[hx,add_zero])
  (by simp only[add_zero];exact le_rfl) hP hvis h1 h2
local notation "activeSites" => clearSet (toE H) jets (hits fam jets H)
theorem solo
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3=2)
  (hfit:Angular18.Fits φ (toE H) δ₀ q c d)
  (hrun:Runs18 (toE H) g.d jets activeSites s t)
  (hplans:Plan H.totalDegree (Raw.index H) n j q c d s t)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨row,hp,hz,rfl,rfl,rfl⟩:=hplans
 obtain⟨p,hc,hr⟩:=hp.proof
 have hv:=hc.regular hh.full g.toMidSetup hh.large
 have ht:=hc.large.trans_lt hv
 have hs:activeSites⊆hits fam jets H:=filter_subset ..
 have h':=hh.full.restrict hs (card_pos.mp (lt_trans (by decide) ht))
 have hR:ShortEq k (toE H):=
  (polyBox_map (E:=E) (altitude_iff.mp hh₁)).short hj ((base_degree H).le.trans hh.full.small)
 have he:∀z∈activeSites,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp hz).2
 have hdeg:=altitude_degree (131071+D.natDegree) hh.prime.ne_zero
 have hd₀:=Nat.mul_le_mul_right H.totalDegree (show 132024≤131071+D.natDegree by
  have:=τ.floor;omega)
 obtain⟨a,w,l,m,e,δ,o,htest,ha,hpay⟩:=hr.get _ _ τ.floor τ.tight (hd₀.trans hdeg) hh₁ hdeg
 rw[zero_add] at hv
 exact forbid τ hh.toAtom h' g hR hφ hf hs he ((by decide:1<0x2386f26fc10000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun hdg hz hfit hp.ok (by exact_mod_cast hv)
  htest ha hpay
theorem finish
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hH:PolyBox k 1100000000 (toE H))
  (hl:Reach18.High H.totalDegree (Raw.index H) n j)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3=2)
  (hfit:Angular18.Fits φ (toE H) δ₀ q c d)
  (hrun:Runs18 (toE H) g.d jets activeSites s t)
  (hplan:Plan H.totalDegree (Raw.index H) n j q c d s t):False:=
 solo τ hh g hφ hf hd hdg hfit hrun hplan hl.bound (hl.low hh g hH τ)
end Angular18
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable{I₀:Finset K}{row:Lane18}{loss:ℕ}{o:Tiers}
namespace Angular18
open Deck
variable{δ₀:Derivation ℤ Φ Φ}
def screenRate(b u:ℕ):=117879^2*Tests.mv b u (originRate b u) (b-2) (u-6)
theorem screen_rate(b u:ℕ):(screenRate b u:ℚ)=720*mid_slice b u (b-2) (u-6):=by
 rw[screenRate,Nat.cast_mul,Tests.mv_eq (show 33*vRate u≤originRate b u from le_max_left ..),Layers.mid_slice]
 push_cast
 ring
def Screened(b u n j q c d s t:ℕ):Prop:=
 ∃m,720*m+screenRate b u≤720*n∧Plan b u m j q c d s t
theorem regular{J:K→ Coord→E}{P G:MvPolynomial Coord E}
  (hc:Grant18 b u m p 0)(h:Full fam J P b u I₀)(g:MidSetup fam J)
  (hn:n<I₀.card)(hcost:720*m+screenRate b u≤720*n)
  (hf:G∈flat.frame E (b-2) (u-6))(hd:¬ P∣G):
  0+1000000*(p+4)<(visible P G J I₀).card:=by
 have hs:=h.mid_singular g
 let T:=(clearSet P J I₀).filter fun z=>eval (J z) G=0
 have ht:(T.card:ℚ)≤ mid_slice b u (b-2) (u-6):=by
  rcases T.eq_empty_or_nonempty with he|he
  · rw[he,card_empty,Nat.cast_zero]
    exact mid_slice_pos h.low h.small _ _
  have sub:T⊆I₀:=(filter_subset _ _).trans (filter_subset _ _)
  exact(h.restrict sub he).mid_intersection g hf hd (fun z hz=>(mem_filter.mp hz).2)
 have hv:(T.card:ℚ)+(visible P G J I₀).card=(clearSet P J I₀).card:=by
  exact_mod_cast card_filter_add_card_filter_not (s:=clearSet P J I₀)
   (fun z=>eval (J z) G=0)
 have he:((I₀.filter (fun z=>eval (J z) (pderiv 3 P)=0)).card:ℚ) +
   (clearSet P J I₀).card=I₀.card:=by
  exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
   (fun z=>eval (J z) (pderiv 3 P)=0)
 have hq:720*(↑(0+1000000*(p+4):ℕ):ℚ)+(rate18 b u:ℚ)≤720*m:=by exact_mod_cast hc.fees
 have hw:720*(m:ℚ)+(screenRate b u:ℚ)≤720*n:=by exact_mod_cast hcost
 rw[ne8e] at hq
 rw[screen_rate] at hw
 unfold Layers.mid_discard at hs
 apply(Nat.cast_lt (α:=ℚ)).mp
 linarith only[hs,he,hq,ht,hv,hw,(Nat.cast_lt.mpr hn:(n:ℚ)<I₀.card)]
variable{G:MvPolynomial Coord E}
local notation "screen" => visible (toE H) G jets (hits fam jets H)
theorem solo_visible
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3=2)
  (hfit:Angular18.Fits φ (toE H) δ₀ q c d)
  (hG:G∈flat.frame E (H.totalDegree-2) (Raw.index H-6))(hno:¬ (toE H)∣G)
  (hrun:Runs18 (toE H) g.d jets screen s t)
  (hplans:Screened H.totalDegree (Raw.index H) n j q c d s t)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨m₀,hcost,row,hp,hz,rfl,rfl,rfl⟩:=hplans
 obtain⟨p,hc,hr⟩:=hp.proof
 have hv:=regular hc hh.full g.toMidSetup hh.large hcost hG hno
 have ht:=hc.large.trans_lt hv
 have hs:screen⊆hits fam jets H:=(filter_subset _ _).trans (filter_subset _ _)
 have h':=hh.full.restrict hs (card_pos.mp (lt_trans (by decide) ht))
 have hR:ShortEq k (toE H):=
  (polyBox_map (E:=E) (altitude_iff.mp hh₁)).short hj ((base_degree H).le.trans hh.full.small)
 have he:∀z∈screen,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp (mem_filter.mp hz).1).2
 have hdeg:=altitude_degree (131071+D.natDegree) hh.prime.ne_zero
 have hd₀:=Nat.mul_le_mul_right H.totalDegree (show 132024≤131071+D.natDegree by
  have:=τ.floor;omega)
 obtain⟨a,w,l,m,e,δ,o,htest,ha,hpay⟩:=hr.get _ _ τ.floor τ.tight (hd₀.trans hdeg) hh₁ hdeg
 rw[zero_add] at hv
 exact forbid τ hh.toAtom h' g hR hφ hf hs he ((by decide:1<0x2386f26fc10000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun hdg hz hfit hp.ok (by exact_mod_cast hv)
  htest ha hpay
theorem finish_visible
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hH:PolyBox k 1100000000 (toE H))
  (hl:Reach18.High H.totalDegree (Raw.index H) n j)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3=2)
  (hfit:Angular18.Fits φ (toE H) δ₀ q c d)
  (hG:G∈flat.frame E (H.totalDegree-2) (Raw.index H-6))(hno:¬ (toE H)∣G)
  (hrun:Runs18 (toE H) g.d jets screen s t)
  (hplan:Screened H.totalDegree (Raw.index H) n j q c d s t):False:=
 solo_visible τ hh g hφ hf hd hdg hfit hG hno hrun hplan hl.bound (hl.low hh g hH τ)
end Angular18
end Aster71.Swell
end
end
