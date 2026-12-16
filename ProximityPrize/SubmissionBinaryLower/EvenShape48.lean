import ProximityPrize.SubmissionBinaryLower.EvenCarrier48
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6200

inductive EvenRows48 (x:ℕ→ℚ) (z:ℚ) : Prop where
  | low (h : EvenRow47 44 16 38 15 11 4 15 3 4 x z) : EvenRows48 x z
  | s128Lower {m : ℚ} (h0 : 256+4*(qDegree x - 524288)≤ yDegree x) (h1 : yDegree x≤2048) (h2 : 5*m≤4100+yDegree x)
      (pay : EvenRow48 19330 9666 8900 4407 3003 3375 4267 605 1130 11889 x z m) : EvenRows48 x z
  | s128Upper {m : ℚ} (h0 : 256+4*(qDegree x - 524288)≤ yDegree x) (h1 : 2304≤ yDegree x) (h2 : 5*m≤500+3*yDegree x)
      (pay : EvenRow48 9671 4836 4447 2108 1597 2655 2122 262 547 2655 x z m) : EvenRows48 x z
  | s128Mid {m : ℚ} (h0 : 256+4*(qDegree x - 524288)≤ yDegree x) (h1 : 3584≤ yDegree x) (h2 : 100*m≤43000+59*yDegree x)
      (pay : EvenRow48 51547 25776 23733 11231 8529 14183 11317 1615 2909 13743 x z m) : EvenRows48 x z
  | s128Big {m : ℚ} (h0 : 256+4*(qDegree x - 524288)≤ yDegree x) (h1 : 4608≤ yDegree x)
      (pay : EvenRow48 1933 967 890 420 321 541 421 61 108 0 x z m) : EvenRows48 x z
  | s256One {m : ℚ} (h0 : 512+4*(qDegree x - 524288)≤ yDegree x) (h1 : yDegree x=512) (h2 : (qDegree x - 524288)=0) (h3 : m≤1)
      (pay : EvenRow48 1289 644 593 281 213 353 283 40 75 364 x z m) : EvenRows48 x z
  | s256Two {m : ℚ} (h0 : 512+4*(qDegree x - 524288)≤ yDegree x) (h1 : yDegree x=1024) (h2 : (qDegree x - 524288)=0) (h3 : m≤128)
      (pay : EvenRow48 1289 644 593 281 213 353 283 40 75 364 x z m) : EvenRows48 x z
  | s256Three {m : ℚ} (h0 : 512+4*(qDegree x - 524288)≤ yDegree x) (h1 : yDegree x=1536) (h2 : (qDegree x - 524288)=256) (h3 : m≤480)
      (pay : EvenRow48 1289 644 593 281 213 353 283 40 75 364 x z m) : EvenRows48 x z
  | s256Four {m : ℚ} (h0 : 512+4*(qDegree x - 524288)≤ yDegree x) (h1 : yDegree x=2048) (h2 : m≤880)
      (pay : EvenRow48 1289 644 593 281 213 353 283 40 75 364 x z m) : EvenRows48 x z
  | s256Five {m : ℚ} (h0 : 512+4*(qDegree x - 524288)≤ yDegree x) (h1 : yDegree x=2560) (h2 : (qDegree x - 524288)=512) (h3 : m≤1600)
      (pay : EvenRow48 4514 2256 2075 983 747 1247 987 121 252 0 x z m) : EvenRows48 x z
  | s256Big {m : ℚ} (h0 : 512+4*(qDegree x - 524288)≤ yDegree x) (h1 : 3072≤ yDegree x)
      (pay : EvenRow48 4514 2256 2075 983 747 1247 987 121 252 0 x z m) : EvenRows48 x z
  | s512One {m : ℚ} (h0 : 1024+4*(qDegree x - 524288)≤ yDegree x) (h1 : yDegree x=1024) (h2 : (qDegree x - 524288)=0) (h3 : m≤1)
      (pay : EvenRow48 1934 967 890 426 315 523 424 54 110 672 x z m) : EvenRows48 x z
  | s512Two {m : ℚ} (h0 : 1024+4*(qDegree x - 524288)≤ yDegree x) (h1 : yDegree x=2048) (h2 : (qDegree x - 524288)=0) (h3 : m≤256)
      (pay : EvenRow48 1934 967 890 426 315 523 424 54 110 672 x z m) : EvenRows48 x z
  | s512Big {m : ℚ} (h0 : 1024+4*(qDegree x - 524288)≤ yDegree x) (h1 : 3072≤ yDegree x)
      (pay : EvenRow48 1933 967 890 425 316 527 423 61 109 0 x z m) : EvenRows48 x z
  | s1024One {m : ℚ} (h0 : 2048+4*(qDegree x - 524288)≤ yDegree x) (h1 : yDegree x=2048) (h2 : (qDegree x - 524288)=0) (h3 : m≤1)
      (pay : EvenRow48 2579 1289 1186 564 424 705 565 71 145 705 x z m) : EvenRows48 x z
  | s1024Big {m : ℚ} (h0 : 2048+4*(qDegree x - 524288)≤ yDegree x) (h1 : 4096≤ yDegree x)
      (pay : EvenRow48 1289 645 593 282 212 353 282 35 74 0 x z m) : EvenRows48 x z
  | s2048Big {m : ℚ} (h0 : 4096+4*(qDegree x - 524288)≤ yDegree x)
      (pay : EvenRow48 1295 647 590 283 212 353 282 0 74 0 x z m) : EvenRows48 x z

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
