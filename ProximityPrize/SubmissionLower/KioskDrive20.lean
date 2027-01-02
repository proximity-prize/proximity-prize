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
theorem kRB.build{s1 s2 s3 s4 s5 s6 s7 s9 s10 s11 s12 s13 s14 s15:Script}
  (v:10000000000000000≤ sc (hEF.aA8 m i.stop) (fun _=>0))
  (h1:hEF.fits m sc s1=true)(h2:hEF.fits m sc s2=true)
  (h3:hEF.fits m sc s3=true)
  (h4:fE4.fits bpB.b mode m sc s4 30=true)
  (h5:fE4.fits bpB.b mode m sc s5 30=true)
  (h6:fE4.fits bpB.b mode m sc s6 30=true)
  (h7:fE4.fits bpB.b mode m sc s7 30=true)
  (h9:(gil.kRG bpB.b).fits m sc s9=true)
  (h10:(gil.kRG bpB.b).fits m sc s10=true)
  (h11:(gil.kRG bpB.b).fits m sc s11=true)
  (h12:kRC.fits m sc s12=true)
  (h13:kRF.fits m sc 13 s13=true)
  (h14:kRF.kRH m sc 14 s14 100000000=true)
  (h15:(gil.kRG bpB.b).fits m sc s15=true)
  (k1:s1.kind=1)(k2:s2.kind=2)(k3:s3.kind=3)
  (k4:s4.kind=4)(k5:s5.kind=5)(k6:s6.kind=6)(k7:s7.kind=7)
  (k9:s9.kind=9)(k10:s10.kind=10)(k11:s11.kind=11)
  (k12:s12.kind=12)(k13:s13.kind=13)(k15:s15.kind=15)
  (hi:2*(m.row m.n).h≤ s15.first):
  kRB i m mode sc:=by
 refine⟨v,⟨_,k1,h1⟩,⟨_,k2,h2⟩,⟨_,k3,h3⟩,?_,
  gil.kRD.kRI (s9:=s9) (s10:=s10) (s11:=s11) (s15:=s15)
   ⟨k9,by intro;omega,h9⟩ ⟨k10,by intro;omega,h10⟩
   ⟨k11,by intro;omega,h11⟩ ⟨k15,fun _=>hi,h15⟩,
  ⟨s12,k12,h12⟩,⟨s13,k13,h13⟩,⟨s14,h14⟩⟩
 intro k hl hh
 rcases (show k=4∨k=5∨k=6∨k=7 by omega) with rfl|rfl|rfl|rfl
 · exact⟨s4,30,k4,h4⟩
 · exact⟨s5,30,k5,h5⟩
 · exact⟨s6,30,k6,h6⟩
 exact⟨s7,30,k7,h7⟩
end ahk.Certificate.a9e.Section
end
