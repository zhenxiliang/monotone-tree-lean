import TreeAudit.LineBands
import TreeAudit.PackedScore

/-! Every consecutive group of at most 20 dimensions uses the maximum
population and minimum smoothing length in that group. -/
namespace TreeAudit.LineScore
open TreeAudit.LineBands TreeAudit.Prefix
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def checks (a b : ℕ) := PackedScore.test 1000000000 768 771 b 31 (smooth a) 1750 width

variable {n d j B : ℕ}
theorem spectral_up (h : Safe n j B) (hp : 768*n ≤ 1000*d) (hu : 1000*d ≤ 771*n) :
    spectral n d (smooth n) (SpectralFixed.widths j width) ≤
      (2*((d:ℝ)/n))^j * D j B := by
  have top := h.top
  have sz := h.size
  rw [h.fixed]
  have block (a b : ℕ) (lo : a ≤ n) (hi : n ≤ b) (ok : checks a b = true) :
      spectral n d (smooth n) (SpectralFixed.widths 31 width) ≤
      (2*((d:ℝ)/n))^31 * D 31 B := by
    have hs : smooth a ≤ smooth n := by unfold smooth;omega
    simpa only [D,Nat.cast_ofNat] using
      PackedScore.certified (Q:=1000000000) (D:=1750) (j:=31) (U:=771) width
        (by decide) (by decide) hu hp (by decide) hs (by omega) (by omega) (by omega) hi ok
  by_cases n650 : n ≤ 669
  · exact block 650 669 (by omega) n650 (by decide +kernel)
  by_cases n670 : n ≤ 689
  · exact block 670 689 (by omega) n670 (by decide +kernel)
  by_cases n690 : n ≤ 709
  · exact block 690 709 (by omega) n690 (by decide +kernel)
  by_cases n710 : n ≤ 729
  · exact block 710 729 (by omega) n710 (by decide +kernel)
  by_cases n730 : n ≤ 749
  · exact block 730 749 (by omega) n730 (by decide +kernel)
  by_cases n750 : n ≤ 769
  · exact block 750 769 (by omega) n750 (by decide +kernel)
  by_cases n770 : n ≤ 789
  · exact block 770 789 (by omega) n770 (by decide +kernel)
  by_cases n790 : n ≤ 809
  · exact block 790 809 (by omega) n790 (by decide +kernel)
  by_cases n810 : n ≤ 829
  · exact block 810 829 (by omega) n810 (by decide +kernel)
  by_cases n830 : n ≤ 849
  · exact block 830 849 (by omega) n830 (by decide +kernel)
  by_cases n850 : n ≤ 869
  · exact block 850 869 (by omega) n850 (by decide +kernel)
  by_cases n870 : n ≤ 889
  · exact block 870 889 (by omega) n870 (by decide +kernel)
  by_cases n890 : n ≤ 909
  · exact block 890 909 (by omega) n890 (by decide +kernel)
  exact block 910 910 (by omega) (by omega) (by decide +kernel)
end TreeAudit.LineScore
