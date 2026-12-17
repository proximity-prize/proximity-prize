import ProximityPrize.SubmissionBinaryLower.EvenCoupon52Lower
import ProximityPrize.SubmissionBinaryLower.EvenCoupon52Wide
import ProximityPrize.SubmissionBinaryLower.EvenRebate51Lower
import ProximityPrize.SubmissionBinaryLower.EvenRebate51Upper
import ProximityPrize.SubmissionBinaryLower.EvenRebate51Mid
import ProximityPrize.SubmissionBinaryLower.EvenRebate51Big
import ProximityPrize.SubmissionBinaryLower.EvenRebate51Wide
import ProximityPrize.SubmissionBinaryLower.EvenCollection49
import ProximityPrize.SubmissionBinaryLower.EvenCommon49
import ProximityPrize.SubmissionBinaryLower.EvenPlus128Lower49
import ProximityPrize.SubmissionBinaryLower.EvenPlus128Upper49
import ProximityPrize.SubmissionBinaryLower.EvenPlus128Big49
import ProximityPrize.SubmissionBinaryLower.EvenShape48
import ProximityPrize.SubmissionBinaryLower.EvenPay128Lower48
import ProximityPrize.SubmissionBinaryLower.EvenPay128Upper48
import ProximityPrize.SubmissionBinaryLower.EvenPay128Mid48
import ProximityPrize.SubmissionBinaryLower.EvenPay128Big48
import ProximityPrize.SubmissionBinaryLower.EvenPay256One48
import ProximityPrize.SubmissionBinaryLower.EvenPay256Five48
import ProximityPrize.SubmissionBinaryLower.EvenPay512One48
import ProximityPrize.SubmissionBinaryLower.EvenPay512Big48
import ProximityPrize.SubmissionBinaryLower.EvenPay1024One48
import ProximityPrize.SubmissionBinaryLower.EvenPay1024Big48
import ProximityPrize.SubmissionBinaryLower.EvenPay2048Big48
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6200

inductive EvenExtra50 (x : ℕ → ℚ) (z db dt back : ℚ) : Prop where
  | s128Lower {m:ℚ} (h0:256+4*(qDegree x - 524288)≤ yDegree x) (h1:yDegree x≤2048) (h2:5*m≤4100+yDegree x)
      (pay:EvenRow49 19330 9666 8900 4407 3003 3375 4267 605 1130 11889 x z m db dt)
      (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
      (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
      (more:EvenRow49 6266 4578 6011 2968 2034 2093 2875 284 753 7104 x z m db dt)
      (rebate : EvenRow50 289 43 0 139 117 100 149 0 42 293 5 x z m db dt back)
      (cost52 : EvenRow50 216 0 217 107 82 59 109 0 30 160 1 x z m db dt (back+8*dt)) : EvenExtra50 x z db dt back
  | s128Upper {m:ℚ} (h0:256+4*(qDegree x - 524288)≤ yDegree x) (h1:2304≤ yDegree x) (h2:5*m≤500+3*yDegree x)
      (pay:EvenRow49 9671 4836 4447 2108 1597 2655 2122 262 547 2655 x z m db dt)
      (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
      (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
      (more:EvenRow49 5914 2663 3608 1712 1289 2145 1715 89 432 1896 x z m db dt)
      (rebate : EvenRow50 232 9 243 114 88 146 116 0 31 169 1 x z m db dt back)
      (cost52 : EvenRow50 195 0 192 96 76 124 99 0 27 150 1 x z m db dt (back+8*dt)) : EvenExtra50 x z db dt back
  | s128Mid {m:ℚ} (h0:256+4*(qDegree x - 524288)≤ yDegree x) (h1:3584≤ yDegree x) (h2:100*m≤43000+59*yDegree x)
      (pay:EvenRow49 51547 25776 23733 11231 8529 14183 11317 1615 2909 13743 x z m db dt)
      (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
      (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
      (more:EvenRow49 5914 2663 3608 1712 1289 2145 1715 89 432 1896 x z m db dt)
      (rebate : EvenRow50 228 0 218 102 81 133 105 0 27 124 1 x z m db dt back)
      (cost52 : EvenRow50 212 0 182 92 75 120 96 0 26 97 1 x z m db dt (back+8*dt)) : EvenExtra50 x z db dt back
  | s128Big {m:ℚ} (h0:256+4*(qDegree x - 524288)≤ yDegree x) (h1:4608≤ yDegree x)
      (pay:EvenRow49 1933 967 890 420 321 541 421 61 108 0 x z m db dt)
      (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
      (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
      (more:EvenRow49 1965 886 1202 569 432 726 568 30 142 0 x z m db dt) (ym:m≤ yDegree x)
      (rebate : EvenRow50 217 27 180 84 67 111 86 0 22 0 1 x z m db dt back)
      (cost52 : EvenRow50 183 0 177 90 73 123 93 0 24 0 1 x z m db dt (back+8*dt)) : EvenExtra50 x z db dt back
  | s256One {m:ℚ} (h0:512+4*(qDegree x - 524288)≤ yDegree x) (h1:yDegree x=512) (h2:(qDegree x - 524288)=0) (h3:m≤1)
      (pay:EvenRow49 1289 644 593 281 213 353 283 40 75 364 x z m db dt)
      (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
      (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
      (rebate : EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back)
      (cost52 : EvenRow50 226 0 239 111 89 31 115 0 31 0 1 x z m db dt (back+8*dt)) : EvenExtra50 x z db dt back
  | s256Two {m:ℚ} (h0:512+4*(qDegree x - 524288)≤ yDegree x) (h1:yDegree x=1024) (h2:(qDegree x - 524288)=0) (h3:m≤128)
      (pay:EvenRow49 1289 644 593 281 213 353 283 40 75 364 x z m db dt)
      (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
      (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
      (rebate : EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back)
      (cost52 : EvenRow50 226 0 239 111 89 31 115 0 31 0 1 x z m db dt (back+8*dt)) : EvenExtra50 x z db dt back
  | s256Three {m:ℚ} (h0:512+4*(qDegree x - 524288)≤ yDegree x) (h1:yDegree x=1536) (h2:(qDegree x - 524288)=256) (h3:m≤480)
      (pay:EvenRow49 1289 644 593 281 213 353 283 40 75 364 x z m db dt)
      (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
      (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
      (rebate : EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back)
      (cost52 : EvenRow50 226 0 239 111 89 31 115 0 31 0 1 x z m db dt (back+8*dt)) : EvenExtra50 x z db dt back
  | s256Four {m:ℚ} (h0:512+4*(qDegree x - 524288)≤ yDegree x) (h1:yDegree x=2048) (h2:m≤880)
      (pay:EvenRow49 1289 644 593 281 213 353 283 40 75 364 x z m db dt)
      (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
      (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
      (rebate : EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back)
      (cost52 : EvenRow50 226 0 239 111 89 31 115 0 31 0 1 x z m db dt (back+8*dt)) : EvenExtra50 x z db dt back
  | s256Five {m:ℚ} (h0:512+4*(qDegree x - 524288)≤ yDegree x) (h1:yDegree x=2560) (h2:(qDegree x - 524288)=512) (h3:m≤1600)
      (pay:EvenRow49 4514 2256 2075 983 747 1247 987 121 252 0 x z m db dt)
      (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
      (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
      (rebate : EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back)
      (cost52 : EvenRow50 226 0 239 111 89 31 115 0 31 0 1 x z m db dt (back+8*dt)) : EvenExtra50 x z db dt back
  | s256Big {m:ℚ} (h0:512+4*(qDegree x - 524288)≤ yDegree x) (h1:3072≤ yDegree x)
      (pay:EvenRow49 4514 2256 2075 983 747 1247 987 121 252 0 x z m db dt)
      (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
      (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt) (ym:m≤ yDegree x)
      (rebate : EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back)
      (cost52 : EvenRow50 226 0 239 111 89 31 115 0 31 0 1 x z m db dt (back+8*dt)) : EvenExtra50 x z db dt back
  | s512One {m:ℚ} (h0:1024+4*(qDegree x - 524288)≤ yDegree x) (h1:yDegree x=1024) (h2:(qDegree x - 524288)=0) (h3:m≤1)
      (pay:EvenRow49 1934 967 890 426 315 523 424 54 110 672 x z m db dt)
      (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
      (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
      (rebate : EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back)
      (cost52 : EvenRow50 555 202 266 153 125 207 160 0 43 109 2 x z m db dt (back+8*dt)) : EvenExtra50 x z db dt back
  | s512Two {m:ℚ} (h0:1024+4*(qDegree x - 524288)≤ yDegree x) (h1:yDegree x=2048) (h2:(qDegree x - 524288)=0) (h3:m≤256)
      (pay:EvenRow49 1934 967 890 426 315 523 424 54 110 672 x z m db dt)
      (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
      (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
      (rebate : EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back)
      (cost52 : EvenRow50 555 202 266 153 125 207 160 0 43 109 2 x z m db dt (back+8*dt)) : EvenExtra50 x z db dt back
  | s512Big {m:ℚ} (h0:1024+4*(qDegree x - 524288)≤ yDegree x) (h1:3072≤ yDegree x)
      (pay:EvenRow49 1933 967 890 425 316 527 423 61 109 0 x z m db dt)
      (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
      (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt) (ym:m≤ yDegree x)
      (rebate : EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back)
      (cost52 : EvenRow50 555 202 266 153 125 207 160 0 43 109 2 x z m db dt (back+8*dt)) : EvenExtra50 x z db dt back
  | s1024One {m:ℚ} (h0:2048+4*(qDegree x - 524288)≤ yDegree x) (h1:yDegree x=2048) (h2:(qDegree x - 524288)=0) (h3:m≤1)
      (pay:EvenRow49 2579 1289 1186 564 424 705 565 71 145 705 x z m db dt)
      (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
      (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
      (rebate : EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back)
      (cost52 : EvenRow50 8 0 8 4 3 5 4 0 2 2 0 x z m db dt (back+8*dt)) : EvenExtra50 x z db dt back
  | s1024Big {m:ℚ} (h0:2048+4*(qDegree x - 524288)≤ yDegree x) (h1:4096≤ yDegree x)
      (pay:EvenRow49 1289 645 593 282 212 353 282 35 74 0 x z m db dt)
      (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
      (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt) (ym:m≤ yDegree x)
      (rebate : EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back)
      (cost52 : EvenRow50 8 0 8 4 3 5 4 0 2 2 0 x z m db dt (back+8*dt)) : EvenExtra50 x z db dt back
  | s2048Big {m:ℚ} (h0:4096+4*(qDegree x - 524288)≤ yDegree x)
      (pay:EvenRow49 1295 647 590 283 212 353 282 0 74 0 x z m db dt)
      (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
      (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt) (ym:m≤ yDegree x)
      (rebate : EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back)
      (cost52 : EvenRow50 21 5 0 6 9 3 9 0 4 0 1 x z m db dt (back+8*dt)) : EvenExtra50 x z db dt back

theorem EvenExtra50.rows {x : ℕ → ℚ} {z db dt back : ℚ} (h : EvenExtra50 x z db dt back) :
    EvenRows49 x z db dt := by
  cases h with
  | s128Lower h0 h1 h2 pay basic help more _ _ => exact .s128Lower h0 h1 h2 pay basic help more
  | s128Upper h0 h1 h2 pay basic help more _ _ => exact .s128Upper h0 h1 h2 pay basic help more
  | s128Mid h0 h1 h2 pay basic help more _ _ => exact .s128Mid h0 h1 h2 pay basic help more
  | s128Big h0 h1 pay basic help more ym _ _ => exact .s128Big h0 h1 pay basic help more ym
  | s256One h0 h1 h2 h3 pay basic help _ _ => exact .s256One h0 h1 h2 h3 pay basic help
  | s256Two h0 h1 h2 h3 pay basic help _ _ => exact .s256Two h0 h1 h2 h3 pay basic help
  | s256Three h0 h1 h2 h3 pay basic help _ _ => exact .s256Three h0 h1 h2 h3 pay basic help
  | s256Four h0 h1 h2 pay basic help _ _ => exact .s256Four h0 h1 h2 pay basic help
  | s256Five h0 h1 h2 h3 pay basic help _ _ => exact .s256Five h0 h1 h2 h3 pay basic help
  | s256Big h0 h1 pay basic help ym _ _ => exact .s256Big h0 h1 pay basic help ym
  | s512One h0 h1 h2 h3 pay basic help _ _ => exact .s512One h0 h1 h2 h3 pay basic help
  | s512Two h0 h1 h2 h3 pay basic help _ _ => exact .s512Two h0 h1 h2 h3 pay basic help
  | s512Big h0 h1 pay basic help ym _ _ => exact .s512Big h0 h1 pay basic help ym
  | s1024One h0 h1 h2 h3 pay basic help _ _ => exact .s1024One h0 h1 h2 h3 pay basic help
  | s1024Big h0 h1 pay basic help ym _ _ => exact .s1024Big h0 h1 pay basic help ym
  | s2048Big h0 pay basic help ym _ _ => exact .s2048Big h0 pay basic help ym

theorem ticket_rows51 {P d y m:ℤ} {x:ℕ→ℚ} {z db dt back:ℚ}
    (level:P=128∨P=256∨P=512∨P=1024∨2048≤ P)
    (fl:2*P+4*d≤ y) (dy:(d:ℚ)=qDegree x-524288) (yy:(y:ℚ)=yDegree x)
    (caps:B6444Jet.Caps48 P d y m) (mp:P%3≠0) (my:m≤ y) (paidTicket:Ticket50 P db dt x z m back):
    EvenExtra50 x z db dt back:=by
  have price := paidTicket.old
  have rebateLower (bound : P = 128) : EvenRow50 289 43 0 139 117 100 149 0 42 293 5 x z m db dt back := by
    simpa only [Int.cast_zero,zero_mul,add_zero] using paidTicket 289 43 0 139 117 100 149 0 42 293 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun st nn rb _ _ => by simpa only [zero_mul,add_zero] using AstraLog6430.even51Lower bound st nn rb)
  have rebateUpper (bound : P = 128) : EvenRow50 232 9 243 114 88 146 116 0 31 169 1 x z m db dt back := by
    simpa only [Int.cast_zero,zero_mul,add_zero] using paidTicket 232 9 243 114 88 146 116 0 31 169 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun st nn rb _ _ => by simpa only [zero_mul,add_zero] using AstraLog6430.even51Upper bound st nn rb)
  have rebateMid (bound : P = 128) : EvenRow50 228 0 218 102 81 133 105 0 27 124 1 x z m db dt back := by
    simpa only [Int.cast_zero,zero_mul,add_zero] using paidTicket 228 0 218 102 81 133 105 0 27 124 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun st nn rb _ _ => by simpa only [zero_mul,add_zero] using AstraLog6430.even51Mid bound st nn rb)
  have rebateBig (bound : P = 128) : EvenRow50 217 27 180 84 67 111 86 0 22 0 1 x z m db dt back := by
    simpa only [Int.cast_zero,zero_mul,add_zero] using paidTicket 217 27 180 84 67 111 86 0 22 0 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun st nn rb _ _ => by simpa only [zero_mul,add_zero] using AstraLog6430.even51Big bound st nn rb)
  have rebateWide (bound : 256 ≤ P) : EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back := by
    simpa only [Int.cast_zero,zero_mul,add_zero] using paidTicket 206 0 0 35 52 87 52 0 18 39 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun st nn rb _ _ => by simpa only [zero_mul,add_zero] using AstraLog6430.even51Wide bound st nn rb)
  have strongLower (bound : P=128) : EvenRow50 216 0 217 107 82 59 109 0 30 160 1 x z m db dt (back+8*dt) := by
    simpa only [Int.cast_ofNat] using paidTicket 216 0 217 107 82 59 109 0 30 160 1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun st nn rb tn mid => by
        simpa only [zero_mul,add_zero] using AstraLog6430.even52Lower bound st
          (by have:=tn; omega) mid)
  have strongUpper (bound : P=128) : EvenRow50 195 0 192 96 76 124 99 0 27 150 1 x z m db dt (back+8*dt) := by
    simpa only [Int.cast_ofNat] using paidTicket 195 0 192 96 76 124 99 0 27 150 1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun st nn rb tn mid => by
        simpa only [zero_mul,add_zero] using AstraLog6430.even52Upper bound st
          (by have:=tn; omega) mid)
  have strongMid (bound : P=128) : EvenRow50 212 0 182 92 75 120 96 0 26 97 1 x z m db dt (back+8*dt) := by
    simpa only [Int.cast_ofNat] using paidTicket 212 0 182 92 75 120 96 0 26 97 1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun st nn rb tn mid => by
        simpa only [zero_mul,add_zero] using AstraLog6430.even52Mid bound st
          (by have:=tn; omega) mid)
  have strongBig (bound : P=128) : EvenRow50 183 0 177 90 73 123 93 0 24 0 1 x z m db dt (back+8*dt) := by
    simpa only [Int.cast_ofNat] using paidTicket 183 0 177 90 73 123 93 0 24 0 1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun st nn rb tn mid => by
        simpa only [zero_mul,add_zero] using AstraLog6430.even52Big bound st
          (by have:=tn; omega) mid)
  have strongX256 (bound : P=256) : EvenRow50 226 0 239 111 89 31 115 0 31 0 1 x z m db dt (back+8*dt) := by
    simpa only [Int.cast_ofNat] using paidTicket 226 0 239 111 89 31 115 0 31 0 1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun st nn rb tn mid => by
        simpa only [zero_mul,add_zero] using AstraLog6430.even52X256 bound st
          (by have:=tn; omega) mid)
  have strongX512 (bound : P=512) : EvenRow50 555 202 266 153 125 207 160 0 43 109 2 x z m db dt (back+8*dt) := by
    simpa only [Int.cast_ofNat] using paidTicket 555 202 266 153 125 207 160 0 43 109 2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun st nn rb tn mid => by
        simpa only [zero_mul,add_zero] using AstraLog6430.even52X512 bound st
          (by have:=tn; omega) mid)
  have strongX1024 (bound : P=1024) : EvenRow50 8 0 8 4 3 5 4 0 2 2 0 x z m db dt (back+8*dt) := by
    simpa only [Int.cast_ofNat] using paidTicket 8 0 8 4 3 5 4 0 2 2 0 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun st nn rb tn mid => by
        simpa only [zero_mul,add_zero] using AstraLog6430.even52X1024 bound st
          (by have:=tn; omega) mid)
  have strongX2048 (bound : 2048 ≤ P) : EvenRow50 21 5 0 6 9 3 9 0 4 0 1 x z m db dt (back+8*dt) := by
    simpa only [Int.cast_ofNat] using paidTicket 21 5 0 6 9 3 9 0 4 0 1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun st nn rb tn mid => by
        simpa only [zero_mul,add_zero] using AstraLog6430.even52X2048 bound st
          (by have:=tn; omega) mid)
  have pp:128≤ P:=by omega
  have basic:=price 10 2 12 4 3 1 4 0 1 0 (by decide) (by decide) (by decide) (by decide) (fun st=>by
    simp only [zero_mul,add_zero,one_mul];exact (AstraLog6430.evenCommon49 pp mp st).1)
  have help:=price 8 6 9 4 3 0 4 0 1 5 (by decide) (by decide) (by decide) (by decide) (fun st=>by
    simp only [zero_mul,add_zero,sub_zero,one_mul];exact (AstraLog6430.evenCommon49 pp mp st).2)
  have ym:(m:ℚ)≤ yDegree x:=by rw [←yy];exact_mod_cast my
  rcases level with h|h|h|h|h
  · rcases caps.level128_48 h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|a
    · have paid:=price 19330 9666 8900 4407 3003 3375 4267 605 1130 11889 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay128Lower48 h st)
      refine .s128Lower ?_  ?_  ?_ paid basic help (price 6266 4578 6011 2968 2034 2093 2875 284 753 7104 (by decide) (by decide) (by decide) (by decide) (fun st=> AstraLog6430.plus128Lower49 h st)) (rebateLower h) (strongLower h)
      · have aux:256+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:y≤2048:=by omega
        rw [←yy]
        exact_mod_cast aux
      · have aux:5*m≤4100+y:=by omega
        rw [←yy]
        exact_mod_cast aux
    · have paid:=price 9671 4836 4447 2108 1597 2655 2122 262 547 2655 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay128Upper48 h st)
      refine .s128Upper ?_  ?_  ?_ paid basic help (price 5914 2663 3608 1712 1289 2145 1715 89 432 1896 (by decide) (by decide) (by decide) (by decide) (fun st=> AstraLog6430.plus128Upper49 h st)) (rebateUpper h) (strongUpper h)
      · have aux:256+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:2304≤ y:=by omega
        rw [←yy]
        exact_mod_cast aux
      · have aux:5*m≤500+3*y:=by omega
        rw [←yy]
        exact_mod_cast aux
    · have paid:=price 51547 25776 23733 11231 8529 14183 11317 1615 2909 13743 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay128Mid48 h st)
      refine .s128Mid ?_  ?_  ?_ paid basic help (price 5914 2663 3608 1712 1289 2145 1715 89 432 1896 (by decide) (by decide) (by decide) (by decide) (fun st=> AstraLog6430.plus128Upper49 h st)) (rebateMid h) (strongMid h)
      · have aux:256+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:3584≤ y:=by omega
        rw [←yy]
        exact_mod_cast aux
      · have aux:100*m≤43000+59*y:=by omega
        rw [←yy]
        exact_mod_cast aux
    · have paid:=price 1933 967 890 420 321 541 421 61 108 0 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay128Big48 h st)
      refine .s128Big ?_  ?_ paid basic help (price 1965 886 1202 569 432 726 568 30 142 0 (by decide) (by decide) (by decide) (by decide) (fun st=> AstraLog6430.plus128Big49 h st)) ym (rebateBig h) (strongBig h)
      · have aux:256+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:4608≤ y:=by omega
        rw [←yy]
        exact_mod_cast aux
  · rcases caps.level256 h with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,c⟩|⟨a,b,c⟩|a
    · have paid:=price 1289 644 593 281 213 353 283 40 75 364 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay256One48 h st)
      refine .s256One ?_  ?_  ?_  ?_ paid basic help (rebateWide (by omega)) (strongX256 h)
      · have aux:512+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:y=512:=by omega
        rw [←yy]
        exact_mod_cast aux
      · have aux:d=0:=by omega
        rw [←dy]
        exact_mod_cast aux
      · have aux:m≤1:=by omega
        exact_mod_cast aux
    · have paid:=price 1289 644 593 281 213 353 283 40 75 364 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay256One48 h st)
      refine .s256Two ?_  ?_  ?_  ?_ paid basic help (rebateWide (by omega)) (strongX256 h)
      · have aux:512+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:y=1024:=by omega
        rw [←yy]
        exact_mod_cast aux
      · have aux:d=0:=by omega
        rw [←dy]
        exact_mod_cast aux
      · have aux:m≤128:=by omega
        exact_mod_cast aux
    · have paid:=price 1289 644 593 281 213 353 283 40 75 364 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay256One48 h st)
      refine .s256Three ?_  ?_  ?_  ?_ paid basic help (rebateWide (by omega)) (strongX256 h)
      · have aux:512+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:y=1536:=by omega
        rw [←yy]
        exact_mod_cast aux
      · have aux:d=256:=by omega
        rw [←dy]
        exact_mod_cast aux
      · have aux:m≤480:=by omega
        exact_mod_cast aux
    · have paid:=price 1289 644 593 281 213 353 283 40 75 364 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay256One48 h st)
      refine .s256Four ?_  ?_  ?_ paid basic help (rebateWide (by omega)) (strongX256 h)
      · have aux:512+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:y=2048:=by omega
        rw [←yy]
        exact_mod_cast aux
      · have aux:m≤880:=by omega
        exact_mod_cast aux
    · have paid:=price 4514 2256 2075 983 747 1247 987 121 252 0 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay256Five48 h st)
      refine .s256Five ?_  ?_  ?_  ?_ paid basic help (rebateWide (by omega)) (strongX256 h)
      · have aux:512+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:y=2560:=by omega
        rw [←yy]
        exact_mod_cast aux
      · have aux:d=512:=by omega
        rw [←dy]
        exact_mod_cast aux
      · have aux:m≤1600:=by omega
        exact_mod_cast aux
    · have paid:=price 4514 2256 2075 983 747 1247 987 121 252 0 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay256Five48 h st)
      refine .s256Big ?_  ?_ paid basic help ym (rebateWide (by omega)) (strongX256 h)
      · have aux:512+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:3072≤ y:=by omega
        rw [←yy]
        exact_mod_cast aux
  · rcases caps.level512 h with ⟨a,b,c⟩|⟨a,b,c⟩|a
    · have paid:=price 1934 967 890 426 315 523 424 54 110 672 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay512One48 h st)
      refine .s512One ?_  ?_  ?_  ?_ paid basic help (rebateWide (by omega)) (strongX512 h)
      · have aux:1024+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:y=1024:=by omega
        rw [←yy]
        exact_mod_cast aux
      · have aux:d=0:=by omega
        rw [←dy]
        exact_mod_cast aux
      · have aux:m≤1:=by omega
        exact_mod_cast aux
    · have paid:=price 1934 967 890 426 315 523 424 54 110 672 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay512One48 h st)
      refine .s512Two ?_  ?_  ?_  ?_ paid basic help (rebateWide (by omega)) (strongX512 h)
      · have aux:1024+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:y=2048:=by omega
        rw [←yy]
        exact_mod_cast aux
      · have aux:d=0:=by omega
        rw [←dy]
        exact_mod_cast aux
      · have aux:m≤256:=by omega
        exact_mod_cast aux
    · have paid:=price 1933 967 890 425 316 527 423 61 109 0 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay512Big48 h st)
      refine .s512Big ?_  ?_ paid basic help ym (rebateWide (by omega)) (strongX512 h)
      · have aux:1024+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:3072≤ y:=by omega
        rw [←yy]
        exact_mod_cast aux
  · rcases caps.level1024 h with ⟨a,b,c⟩|a
    · have paid:=price 2579 1289 1186 564 424 705 565 71 145 705 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay1024One48 h st)
      refine .s1024One ?_  ?_  ?_  ?_ paid basic help (rebateWide (by omega)) (strongX1024 h)
      · have aux:2048+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:y=2048:=by omega
        rw [←yy]
        exact_mod_cast aux
      · have aux:d=0:=by omega
        rw [←dy]
        exact_mod_cast aux
      · have aux:m≤1:=by omega
        exact_mod_cast aux
    · have paid:=price 1289 645 593 282 212 353 282 35 74 0 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay1024Big48 h st)
      refine .s1024Big ?_  ?_ paid basic help ym (rebateWide (by omega)) (strongX1024 h)
      · have aux:2048+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:4096≤ y:=by omega
        rw [←yy]
        exact_mod_cast aux
  · have paid:=price 1295 647 590 283 212 353 282 0 74 0 (by decide) (by decide) (by decide) (by decide)
      (fun st=> AstraLog6430.pay2048Big48 h st)
    refine .s2048Big ?_ paid basic help ym (rebateWide (by omega)) (strongX2048 h)
    · have aux:4096+4*d≤ y:=by omega
      rw [←dy,←yy]
      exact_mod_cast aux

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
