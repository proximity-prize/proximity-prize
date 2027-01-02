import ProximityPrize.SubmissionLower.KioskShop20
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE.gip ahk.Dual a9c
open scoped Classical
variable[iρ:bpB]
variable{N:Net Ω (Fin 5)}{C M G h f:ℕ}{E:ℚ}{P:Ideal R}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
variable{L:aeP (value M)}{ls:List Bin}{p:f8P}{xx:ℕ→ℕ}
variable{a b:Certificate.Interval.gio E}{v:Family}{r:Entry}
open baw.avW.Mixed.dQE.kRE
open ahk.Geo.ahm ahk.Geo.ahm.Sea.gcS a9c.aAy
open ahk.Certificate.aOL.bpD (khO)
variable{t:Finset K}{u:I→K}{B V:Polynomial K}{f₀:a5j}{z mode:ℕ}
variable{sc:gil.Score}{m:a9c.avX}
variable{O:khO}{dQN:bpA}{rows:aeP (value 11168834)}
def kRZ(i:Bin)(mode:ℕ):Prop:=
 ∃(m:a9c.avX) (O:khO) (dQN:bpA) (s:Scheme) (q:List Lot) (n:ℕ),
  kR0 i m∧bpC O dQN i m∧kRX.kR3 i m s q n=true ∧
  kRB i m mode (kRX.score q s)
def kR1(i:Bin):Prop:=kRZ i 0∨(kRZ i 1∧kRZ i 2)
def kRK(l:List Bin):Prop:= ∀i∈l,kR1 i
theorem kRK.cons{l:List Bin}(h:kR1 i)(hs:kRK l):
  kRK (i::l):=by
 intro j hj
 rcases List.mem_cons.mp hj with rfl|h'
 · exact h
 exact hs j h'
theorem kRK.nil:kRK []:=by intro i hi;contradiction
theorem kRZ.aPM(a:kRZ i mode)
  (aCF:kRY g w t h N rows i j cut)
  (c:Chord u g t B V f₀ z w)(agree:∀x∈t,178276≤(marks u (g x)).card)
  (hl:z+1097≤B.natDegree)(hu:B.natDegree+z≤1144)
  (hroot:kRp.kRy (kRp.kRz bpB.b) ≤
   baw.Lift.d3g.d3i B)
  (time:∀P∈hFt N (kR9.cost h*1000) i
   (kR7 N (kR9.cost h*1000) i t cut) cut,kRo P →
   fE4.interval mode (hE5 i N (kR9.cost h*1000) P)):
  False:=by
 obtain⟨m,O,dQN,s,probes,n,shop,bhv,ready,kR5⟩:=a
 have sel:=aCF.sel
 rw[←kR8] at sel
 apply aCF.kR2 bhv ready
 intro P hp
 exact shop.bpa bhv kR5 aCF.reg sel aCF.data aCF.low aCF.high aCF.size c
  agree hl hu hroot hp (time P hp)
theorem kRK.aPM(all:kRK (bp0 :: kRQ))
  (aCF:kRY g w t h N rows i j cut)
  (c:Chord u g t B V f₀ z w)(agree:∀x∈t,178276≤(marks u (g x)).card)
  (hl:z+1097≤B.natDegree)(hu:B.natDegree+z≤1144)
  (hroot:kRp.kRy (kRp.kRz bpB.b) ≤
   baw.Lift.d3g.d3i B)
  : False:=by
 have choice:=all i aCF.sel.hFQ.row
 rcases choice with a|⟨a,b⟩
 · exact a.aPM aCF c agree hl hu hroot (fun _ _ _=>⟨by simp,by simp⟩)
 let C:=kR9.cost h*1000
 let Δ:=kR7 N C i t cut
 let I:=hFt N C i Δ cut
 rcases kR4 aCF.sel.hFy le_rfl i (I:=I) (valid:=kRo) (fun _ _ e=>e) with hLi|a4b
 · refine b.aPM aCF c agree hl hu hroot (fun P hp e=>⟨by simp,fun _=> ?_⟩)
   exact hLi P hp e
 obtain⟨P,hp,e,ht,adu⟩:=a4b
 refine a.aPM aCF c agree hl hu hroot (fun Q hq eq=>⟨fun _=> ?_,by simp⟩)
 by_cases auP:P=Q
 · subst Q;exact .inl ht
 exact .inr (adu Q hq eq auP)
open baw.Lift.d3g
def kRJ(p:Bracket)(root:ℕ):Prop:=
 ∀{r:I→K} {g:a5j} {t:Finset K} {B V:Polynomial K}
  {F:a5j}{a:ℕ}{w:K},Chord r g t B V F a w →
  264940000000000000=t.card →
  (∀z∈t,178276≤(marks r (g z)).card) →
  a+1097≤B.natDegree→B.natDegree+a≤1144 →
  root≤d3i B →
  p.aCO g w t (B.natDegree+a) (d3i B)→False
theorem kRK.j4q(all:kRK (bp0 :: kRQ)):
  kRJ kR9 (kRp.kRy (kRp.kRz bpB.b)):=by
 intro r g t B V F a w c hT hm lo hi hroot abd
 have ha:Agreement g w t (B.natDegree+a):=
  ⟨r,B,V,F,a,c,hm,by omega,le_rfl,by omega⟩
 obtain⟨_,_,_,_,_,sc⟩:=kR6 ha hT (by omega) hi abd
 exact all.aPM sc c hm lo hi hroot
end ahk.Certificate.a9e.Section
end
