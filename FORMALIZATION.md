# From calibrated values to the Lean statements

| Paper | Checked statements | Boundary |
|---|---|---|
| Theorem 1, explicit strict comparison | [Market](lean/Market.lean), [Anchors](lean/Anchors.lean), [Selection](lean/Selection.lean): `fine_exists`, `pooled_exists`, `fine_unique`, `pooled_metrics`, `fine_metrics`, `every_selection` | All real nonnegative bids in the stated coordinates; not just a grid. The minimality part of Theorem 1 is a paper proof. |
| Theorem 2, welfare lower bound | [Floor](lean/Floor.lean), [Uniform](lean/Uniform.lean): `welfare_floor`, `UniformPNE.replies`, `UniformPNE.coarser` | All finite weighted value tables satisfying the nonnegative uniform-bidding model; no sharpness or limit claim in these declarations. |

## Scaling, ties and deviations

1. Market.lean through Selection.lean use the three-user market of §3 of the preprint, not the designated profile example in the source. The explicit priority comparisons are aw, bw, cw. For A, constant bid x in units of 1/21 is the multiplier times 21, a bijection from the nonnegative reals to themselves. For B and C, y and z are the original uniform multipliers. Gross values in units of 1/21 are (21,21,21), (3,16,20), (3,7,15). Pooled totals are row sums (63,39,25), all positive, so the nonnegative total bid coordinates p,q,r in Pooled are also bijective reparametrizations of multipliers. Dividing the gross totals and payments by 63 returns the per-user figures.
2. Pacing.fine_exists and pooled_exists directly quantify over all nonnegative real unilateral bids in these coordinates. Fine.out handles last priority by a small price reduction, Fine.last_floor excludes profitable entry, Fine.first and Fine.last fix two assignments, Fine.anchor pins the last tie, and fine_unique controls the losing multiplier without an artificial unit cap. Pacing.every_selection states existence on both sides and strict revenue and welfare decrease for all selections.
3. The finite-K floor uses a different path from the AM-GM paragraph in the manuscript. Tangent.lean proves a tangent inequality for integer powers by elementary induction. Envelope.lean packages an ordered list of prefix deviation inequalities in Envelope u n V R, where u is a bidder's utility, V the summed comparator value and R the sum of actual prices on those blocks. For a remaining utility fraction s in [0,1], the stronger bound
   $$
     V-(s u+R)\le V((n-s)/n)^n
   $$
   gives the desired fraction at s=1. Strip the final block of mass w and price ratio p and for V>0 let d=w/V. If d>=s, charge s times the deviation to win the entire prefix and use the tangent inequality at 1. If d<s, charge only d times the deviation and apply the induction hypothesis with s−d on the shorter prefix. For n+1 original blocks, the needed inequality is
   $$
     (1-d)((n-s+d)/n)^n\le((n+1-s)/(n+1))^{n+1}.
   $$
   This is exactly the tangent inequality at y=(n-s+d)/n, evaluated at x=(n+1-s)/(n+1), since (n+1)x−ny=1−d. Zero-mass dummy blocks with quote 1 pad the count to K without affecting the inequality.
4. Thresholds.lean realizes the prefix data from arbitrary finite subsets by removing a largest actual-price/assigned-value ratio at each step. Strictly exceeding each target price suffices via a midpoint argument, not an assumed tie win at equality. Zero-value comparator blocks may be omitted. Floor.lean groups arbitrary comparator blocks by bidder and adds all actual revenues back into the equilibrium payoffs. Uniform.lean derives its deviation interface from actual highest-bid winner functions and pure best responses; UniformPNE.coarser compares the fine market with any copied coarse allocation. Values already include nonnegative cluster weights. Thus the inner sums are precisely the calibrated aggregate values, even where several fine blocks share an owner. The generic guarantee does not require a specific priority rule.
5. The parameter families approaching the infima in the limit, the K=2 selection barrier, the argument for strict nonattainment on positive cells, bibliographic screening, and the source-to-model interpretation are mathematical arguments supported by separate checks, not included in the listed Lean coverage.
