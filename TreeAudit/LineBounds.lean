import TreeAudit.BlockBounds

namespace TreeAudit.LineBounds
open TreeAudit.BlockBounds

def box : Box := ⟨650,910,768,771,325,1422⟩

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem section500 {d : ℕ} (hl : 500 ≤ d) (hu : d < 520) :
    Inside box (threshold d+1) d := by
  have ok : block box 500 [650,652,653,654,656,657,658,659,661,662,663,665,666,667,669,670,671,672,674,675] = true := by decide +kernel
  exact checked ok hl hu

theorem section520 {d : ℕ} (hl : 520 ≤ d) (hu : d < 540) :
    Inside box (threshold d+1) d := by
  have ok : block box 520 [676,678,679,680,681,683,684,685,687,688,689,691,692,693,694,696,697,698,700,701] = true := by decide +kernel
  exact checked ok hl hu

theorem section540 {d : ℕ} (hl : 540 ≤ d) (hu : d < 560) :
    Inside box (threshold d+1) d := by
  have ok : block box 540 [702,703,705,706,707,709,710,711,713,714,715,716,718,719,720,722,723,724,725,727] = true := by decide +kernel
  exact checked ok hl hu

theorem section560 {d : ℕ} (hl : 560 ≤ d) (hu : d < 580) :
    Inside box (threshold d+1) d := by
  have ok : block box 560 [728,729,731,732,733,735,736,737,738,740,741,742,744,745,746,747,749,750,751,753] = true := by decide +kernel
  exact checked ok hl hu

theorem section580 {d : ℕ} (hl : 580 ≤ d) (hu : d < 600) :
    Inside box (threshold d+1) d := by
  have ok : block box 580 [754,755,757,758,759,760,762,763,764,766,767,768,769,771,772,773,775,776,777,779] = true := by decide +kernel
  exact checked ok hl hu

theorem section600 {d : ℕ} (hl : 600 ≤ d) (hu : d < 620) :
    Inside box (threshold d+1) d := by
  have ok : block box 600 [780,781,782,784,785,786,788,789,790,791,793,794,795,797,798,799,801,802,803,804] = true := by decide +kernel
  exact checked ok hl hu

theorem section620 {d : ℕ} (hl : 620 ≤ d) (hu : d < 640) :
    Inside box (threshold d+1) d := by
  have ok : block box 620 [806,807,808,810,811,812,813,815,816,817,819,820,821,823,824,825,826,828,829,830] = true := by decide +kernel
  exact checked ok hl hu

theorem section640 {d : ℕ} (hl : 640 ≤ d) (hu : d < 660) :
    Inside box (threshold d+1) d := by
  have ok : block box 640 [832,833,834,835,837,838,839,841,842,843,845,846,847,848,850,851,852,854,855,856] = true := by decide +kernel
  exact checked ok hl hu

theorem section660 {d : ℕ} (hl : 660 ≤ d) (hu : d < 680) :
    Inside box (threshold d+1) d := by
  have ok : block box 660 [858,859,860,861,863,864,865,867,868,869,870,872,873,874,876,877,878,880,881,882] = true := by decide +kernel
  exact checked ok hl hu

theorem section680 {d : ℕ} (hl : 680 ≤ d) (hu : d < 700) :
    Inside box (threshold d+1) d := by
  have ok : block box 680 [883,885,886,887,889,890,891,892,894,895,896,898,899,900,902,903,904,905,907,908] = true := by decide +kernel
  exact checked ok hl hu

theorem bounds {d : ℕ} (hl : 500 ≤ d) (hu : d ≤ 699) :
    Inside box (threshold d+1) d := by
  by_cases h500 : d < 520
  · exact section500 (by omega) h500
  by_cases h520 : d < 540
  · exact section520 (by omega) h520
  by_cases h540 : d < 560
  · exact section540 (by omega) h540
  by_cases h560 : d < 580
  · exact section560 (by omega) h560
  by_cases h580 : d < 600
  · exact section580 (by omega) h580
  by_cases h600 : d < 620
  · exact section600 (by omega) h600
  by_cases h620 : d < 640
  · exact section620 (by omega) h620
  by_cases h640 : d < 660
  · exact section640 (by omega) h640
  by_cases h660 : d < 680
  · exact section660 (by omega) h660
  exact section680 (by omega) (by omega)
end TreeAudit.LineBounds
