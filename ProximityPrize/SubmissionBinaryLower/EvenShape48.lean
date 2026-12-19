import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaTerminalLogArithmetic6430
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 3600000
set_option maxRecDepth 6200
def EvenRow49 (A0 A1 V D0 U F W AA C0 JT:ℤ) (x:ℕ→ℚ) (z m db dt:ℚ):Prop:=
 2*(V*x 6 - A0*(x 4+x 5)+A1*x 5)+2*(2*D0+U+W)*db+(2*D0+3*U-W)*dt ≤
  2*(D0*(x 10/2)+U*uDegree x-W*(qDegree x-x 14)-
  F*yDegree x+AA*(x 8-z)+C0*((qDegree x-524288)+yDegree x/4)+JT*m)
inductive EvenRows49 (x:ℕ→ℚ) (z db dt:ℚ):Prop where
 | s32Tiny {m:ℚ} (h0:64+4*(qDegree x - 524288)≤ yDegree x)
   (pay:EvenRow49 46067 23035 21210 10655 7005 11670 10000 1443 2523 0 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt) (ym:m≤ yDegree x):EvenRows49 x z db dt
 | s64Tiny {m:ℚ} (h0:128+4*(qDegree x - 524288)≤ yDegree x)
   (pay:EvenRow49 45716 22860 21048 9924 7600 12696 10000 1432 2576 0 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt) (ym:m≤ yDegree x):EvenRows49 x z db dt
 | s128Lower {m:ℚ} (h0:256+4*(qDegree x - 524288)≤ yDegree x) (h1:yDegree x≤2048) (h2:5*m≤4100+yDegree x)
   (pay:EvenRow49 19330 9666 8900 4407 3003 3375 4267 605 1130 11889 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
   (more:EvenRow49 6266 4578 6011 2968 2034 2093 2875 284 753 7104 x z m db dt):EvenRows49 x z db dt
 | s128Upper {m:ℚ} (h0:256+4*(qDegree x - 524288)≤ yDegree x) (h1:2304≤ yDegree x) (h2:5*m≤500+3*yDegree x)
   (pay:EvenRow49 9671 4836 4447 2108 1597 2655 2122 262 547 2655 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
   (more:EvenRow49 5914 2663 3608 1712 1289 2145 1715 89 432 1896 x z m db dt):EvenRows49 x z db dt
 | s128Mid {m:ℚ} (h0:256+4*(qDegree x - 524288)≤ yDegree x) (h1:3584≤ yDegree x) (h2:100*m≤43000+59*yDegree x)
   (pay:EvenRow49 51547 25776 23733 11231 8529 14183 11317 1615 2909 13743 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
   (more:EvenRow49 5914 2663 3608 1712 1289 2145 1715 89 432 1896 x z m db dt):EvenRows49 x z db dt
 | s128Big {m:ℚ} (h0:256+4*(qDegree x - 524288)≤ yDegree x) (h1:4608≤ yDegree x)
   (pay:EvenRow49 1933 967 890 420 321 541 421 61 108 0 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
   (more:EvenRow49 1965 886 1202 569 432 726 568 30 142 0 x z m db dt) (ym:m≤ yDegree x):EvenRows49 x z db dt
 | s256One {m:ℚ} (h0:512+4*(qDegree x - 524288)≤ yDegree x) (h1:yDegree x=512) (h2:(qDegree x - 524288)=0) (h3:m≤1)
   (pay:EvenRow49 1289 644 593 281 213 353 283 40 75 364 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt):EvenRows49 x z db dt
 | s256Two {m:ℚ} (h0:512+4*(qDegree x - 524288)≤ yDegree x) (h1:yDegree x=1024) (h2:(qDegree x - 524288)=0) (h3:m≤128)
   (pay:EvenRow49 1289 644 593 281 213 353 283 40 75 364 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt):EvenRows49 x z db dt
 | s256Three {m:ℚ} (h0:512+4*(qDegree x - 524288)≤ yDegree x) (h1:yDegree x=1536) (h2:(qDegree x - 524288)=256) (h3:m≤480)
   (pay:EvenRow49 1289 644 593 281 213 353 283 40 75 364 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt):EvenRows49 x z db dt
 | s256Four {m:ℚ} (h0:512+4*(qDegree x - 524288)≤ yDegree x) (h1:yDegree x=2048) (h2:m≤880)
   (pay:EvenRow49 1289 644 593 281 213 353 283 40 75 364 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt):EvenRows49 x z db dt
 | s256Five {m:ℚ} (h0:512+4*(qDegree x - 524288)≤ yDegree x) (h1:yDegree x=2560) (h2:(qDegree x - 524288)=512) (h3:m≤1600)
   (pay:EvenRow49 4514 2256 2075 983 747 1247 987 121 252 0 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt):EvenRows49 x z db dt
 | s256Big {m:ℚ} (h0:512+4*(qDegree x - 524288)≤ yDegree x) (h1:3072≤ yDegree x)
   (pay:EvenRow49 4514 2256 2075 983 747 1247 987 121 252 0 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt) (ym:m≤ yDegree x):EvenRows49 x z db dt
 | s512One {m:ℚ} (h0:1024+4*(qDegree x - 524288)≤ yDegree x) (h1:yDegree x=1024) (h2:(qDegree x - 524288)=0) (h3:m≤1)
   (pay:EvenRow49 1934 967 890 426 315 523 424 54 110 672 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt):EvenRows49 x z db dt
 | s512Two {m:ℚ} (h0:1024+4*(qDegree x - 524288)≤ yDegree x) (h1:yDegree x=2048) (h2:(qDegree x - 524288)=0) (h3:m≤256)
   (pay:EvenRow49 1934 967 890 426 315 523 424 54 110 672 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt):EvenRows49 x z db dt
 | s512Big {m:ℚ} (h0:1024+4*(qDegree x - 524288)≤ yDegree x) (h1:3072≤ yDegree x)
   (pay:EvenRow49 1933 967 890 425 316 527 423 61 109 0 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt) (ym:m≤ yDegree x):EvenRows49 x z db dt
 | s1024One {m:ℚ} (h0:2048+4*(qDegree x - 524288)≤ yDegree x) (h1:yDegree x=2048) (h2:(qDegree x - 524288)=0) (h3:m≤1)
   (pay:EvenRow49 2579 1289 1186 564 424 705 565 71 145 705 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt):EvenRows49 x z db dt
 | s1024Big {m:ℚ} (h0:2048+4*(qDegree x - 524288)≤ yDegree x) (h1:4096≤ yDegree x)
   (pay:EvenRow49 1289 645 593 282 212 353 282 35 74 0 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt) (ym:m≤ yDegree x):EvenRows49 x z db dt
 | s2048Big {m:ℚ} (h0:4096+4*(qDegree x - 524288)≤ yDegree x)
   (pay:EvenRow49 1295 647 590 283 212 353 282 0 74 0 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt) (ym:m≤ yDegree x):EvenRows49 x z db dt
