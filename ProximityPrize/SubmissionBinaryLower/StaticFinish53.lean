import ProximityPrize.SubmissionBinaryLower.StaticEven53
import ProximityPrize.SubmissionBinaryLower.StaticG53
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem Core48.closure53 {x:ℕ→ℚ} {z:ℚ} (base:Core48 x z) (ar:Core48.still x z)
  (alpha:Exposure53 x z):False:=by
 have b:=base.plain53
 rcases ar with ⟨ri,le,w⟩|⟨ri,le,w⟩
 ·exact closeStaticG53 b alpha ri le w
 exact closeStaticEven53 b alpha ri le w
theorem Core48.Low {x:ℕ→ℚ} {z:ℚ} (base:Core48 x z) (ar:Core48.still x z):
 x 4+x 5≤20320:=by
 by_contra h
 have lost:=le_of_not_ge h
 have b:=base.plain53
 apply base.closure53 ar
 constructor
 ·linarith only [b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.odd,b.short39,lost,b.n1]
 ·linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.odd,b.short39,b.r2,lost,b.n1]
 ·linarith only [b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.odd,b.short39,lost,b.n1]
 ·left;constructor
  ·linarith only [b.n0,b.n3,b.p8,b.p10,b.p11,b.short39,lost,b.n1,b.p14]
  ·linarith only [b.hz,b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.r0,lost,b.n1,b.p8,b.p14]
  ·left;constructor
   ·linarith only [b.n1,b.n3,b.p8,b.p11,b.short39,lost,b.n0,b.p14]
   ·left;exact lost
theorem Core48.High {x:ℕ→ℚ} {z:ℚ} (base:Core48 x z) (ar:Core48.still x z):
 x 6≤15911:=by
 by_contra h
 have lost:=le_of_not_ge h
 have b:=base.plain53
 apply base.closure53 ar
 constructor
 ·linarith only [b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.odd,b.short39,lost,b.n3]
 ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.short39,b.r2,lost,b.n3,b.p8]
 ·linarith only [b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.odd,b.short39,lost,b.n3]
 ·left;constructor
  ·linarith only [b.n0,b.n1,b.p8,b.p10,b.p11,b.short39,lost,b.n3,b.p14]
  ·linarith only [b.hz,b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.r0,lost,b.n3,b.p8,b.p14]
  ·left;constructor
   ·linarith only [b.n0,b.n1,b.p8,b.p11,b.short39,lost,b.n3,b.p14]
   ·right;left;exact lost
theorem Core48.Area {x:ℕ→ℚ} {z:ℚ} (base:Core48 x z) (ar:Core48.still x z):
 x 4+x 5+x 6≤22832:=by
 by_contra h
 have lost:=le_of_not_ge h
 have b:=base.plain53
 apply base.closure53 ar
 constructor
 ·linarith only [b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.odd,b.short39,lost,b.n1]
 ·linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.odd,b.short39,b.r2,lost,b.n1]
 ·linarith only [b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.odd,b.short39,lost,b.n1]
 ·left;constructor
  ·linarith only [b.n0,b.n3,b.p8,b.p10,b.p11,b.short39,lost,b.n1,b.p14]
  ·linarith only [b.hz,b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.r0,lost,b.n1,b.p8,b.p14]
  ·left;constructor
   ·linarith only [b.n1,b.n3,b.p8,b.p11,b.short39,lost,b.n0,b.p14]
   ·right;right;exact lost
theorem Core48.Den {x:ℕ→ℚ} {z:ℚ} (base:Core48 x z) (ar:Core48.still x z):
 236330≤ z:=by
 by_contra h
 have lost:=le_of_not_ge h
 have b:=base.plain53
 apply base.closure53 ar
 constructor
 ·linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.odd,b.op1,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.odd,b.op1,b.r2,lost]
 ·linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.odd,b.op1,lost]
 ·left;constructor
  ·linarith only [b.n0,b.n1,b.n3,b.p8,b.p10,b.p11,b.op1,lost,b.p14]
  ·linarith only [b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,lost,b.p8,b.p14]
  ·right;constructor
   ·linarith only [b.n1,b.n3,lost,b.n0,b.p8,b.p14]
   ·left;exact lost
theorem Core48.Wedge52 {x:ℕ→ℚ} {z:ℚ} (base:Core48 x z) (ar:Core48.still x z):
 1000*x 1+1538*(x 4+x 5)≤244140000+250*z:=by
 by_contra h
 have lost:=le_of_not_ge h
 have b:=base.plain53
 apply base.closure53 ar
 constructor
 ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.odd,b.short39,b.op1,lost,b.n3]
 ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.odd,b.short39,b.op1,b.r2,lost,b.n3]
 ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.odd,b.short39,b.op1,lost,b.n3]
 ·left;constructor
  ·linarith only [b.n0,b.n1,b.p8,b.p10,b.p11,b.short39,b.op1,lost,b.n3,b.p14]
  ·linarith only [b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.op1,b.r0,lost,b.n3,b.p8,b.p14]
  ·right;constructor
   ·linarith only [b.n0,b.n1,b.short39,b.op1,lost,b.n3,b.p8,b.p14]
   ·right;exact lost
theorem Core48.Spread {x:ℕ→ℚ} {z:ℚ} (base:Core48 x z) (ar:Core48.still x z):
 3*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+13*(x 1+x 4+x 5)≤4194303+8*x 6:=by
 by_contra h
 have lost:=le_of_not_ge h
 have b:=base.plain53
 apply base.closure53 ar
 constructor
 ·linarith only [b.hz,b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.odd,b.s,b.op1,b.r2,b.r3,lost,b.p8]
 ·linarith only [b.hz,b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r0,b.r2,lost,b.p8]
 ·linarith only [b.hz,b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.odd,b.op1,b.r2,b.r3,lost,b.p8]
 ·right;constructor
  ·linarith only [b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p13,b.p14,b.p16,b.odd,b.op1,b.r2,lost]
  ·left;exact lost
theorem Core48.Volume {x:ℕ→ℚ} {z:ℚ} (base:Core48 x z) (ar:Core48.still x z):
 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5≤80231:=by
 by_contra h
 have lost:=le_of_not_ge h
 have b:=base.plain53
 apply base.closure53 ar
 constructor
 ·linarith only [b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,lost]
 ·linarith only [b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,lost,b.p14]
 ·linarith only [b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p13,b.p16,b.p17,b.op1,b.r0,b.r2,b.r3,lost,b.p14]
 ·right;constructor
  ·linarith only [b.hz,b.n0,b.n3,b.p8,b.p9,b.p13,b.p16,b.short39,b.op1,b.r0,b.r1,b.r2,lost,b.n1,b.p14]
  ·right;left;exact lost
theorem Core48.Edge54 {x:ℕ→ℚ} {z:ℚ} (base:Core48 x z) (ar:Core48.still x z):
 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)≤ -1:=by
 by_contra h
 have lost:=le_of_not_ge h
 have b:=base.plain53
 apply base.closure53 ar
 constructor
 ·linarith only [b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.odd,b.short39,lost,b.n3]
 ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.odd,b.short39,b.r0,lost,b.n3]
 ·linarith only [b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.odd,b.short39,b.r3,lost,b.n3]
 ·right;constructor
  ·linarith only [b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.odd,b.s,b.short39,lost,b.n3]
  ·right;right;exact lost
theorem Core48.Time {x:ℕ→ℚ} {z:ℚ} (base:Core48 x z) (ar:Core48.still x z):
 x 1+x 4+x 5≤323318:=by
 have b:=base.plain53
 linarith only [b.n0,b.n1,b.short39,base.High ar]
theorem Core48.Variation {x:ℕ→ℚ} {z:ℚ} (base:Core48 x z) (ar:Core48.still x z):
 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<0:=by
 have b:=base.plain53
 linarith only [base.Edge54 ar]
theorem Core48.Dense {x:ℕ→ℚ} {z:ℚ} (base:Core48 x z) (ar:Core48.still x z)
:
 x 1+6*(x 4+x 5)≤522700:=by
 linarith only [base.Time ar,base.Low ar]
