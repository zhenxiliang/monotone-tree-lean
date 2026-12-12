import TreeAudit.Packed

/-! Leaf and extension certificates with arbitrary (untrusted) integer
lookups. The actual packed data and inverse maps are checked at every index.
A separate soundness theorem translates these checks into a table. -/
namespace TreeAudit.BlockCheck

structure Raw where
  entry : ℕ → ℕ
  edge : ℕ → ℕ
  inv : ℕ → ℕ
  ext : ℕ → ℕ
  tag : ℕ → Bool
  back : ℕ → ℕ

def testAt (n d : ℕ) (r : Raw) (i : ℕ) : Bool :=
  let v := r.entry i
  let u := r.ext i
  let p := r.entry (i/2)
  decide (v < 2^n) &&
  (i == 0 || r.inv v == i) &&
  (if i < 2 then v == 0 else
    decide (r.edge i < n) && (p ||| (1 <<< r.edge i)) == v) &&
  (decide (i < 2^d) ||
    (decide (u < 2^n) && (v &&& u == v) && (!(v == u)) &&
      (r.back (2*u + (r.tag i).toNat) == i)))

def chunk (n d : ℕ) (r : Raw) (k : ℕ) : Bool :=
  (List.range 1024).all (fun i => testAt n d r (1024*k+i))

end TreeAudit.BlockCheck
