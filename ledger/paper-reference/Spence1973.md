# Assumption record for Papers.Spence1973

This is a model adaptation. Source pages motivate the economic assumptions. The local results are derived in the accompanying article. See its assumption tables for the field definitions. Theorem signatures are in [statements.txt](../../statements.txt).

| Source or basis | Lean declaration | Conditions | Interpretation |
|---|---|---|---|
| Spence 1973 pp. 358-363 | `Papers.Spence1973.Market` | Two productivities | Positive gap, interior prior and ordered positive slopes |
| Spence 1973 pp. 358-363 | `Papers.Spence1973.pool` | Prior and gap | Expected productivity relative to low |
| Riley 1979 terminology and MIT 14.126 slide 17 | `Papers.Spence1973.riley` | Gap and low cost | Low type indifferent to imitation |
| Derived here | `Papers.Spence1973.slopes` | Market | Positive low-type slope |
| Derived here | `Papers.Spence1973.singleCrossing` | Real x below y | Low type pays strictly more for the increment |
| Derived here | `Papers.Spence1973.poolBounds` | Market | Mean strictly between productivities |
| Derived here | `Papers.Spence1973.posterior` | Any real wage | Wage feasibility equals posterior feasibility |
| Spence 1973 pp. 358-363 | `Papers.Spence1973.PBE` | Signals x and y, schedule w | Nonnegative signals, Bayes wages and both global optima |
| Model convention | `Papers.Spence1973.Outcome` | Signal pair | Some wage schedule supports the pair |
| Derived here | `Papers.Spence1973.outside` | PBE | Zero education guarantees nonnegative payoff |
| Derived here | `Papers.Spence1973.separating` | Distinct signals | Zero low signal and both incentive bounds |
| Derived here | `Papers.Spence1973.pooling` | Common signal | Feasibility and low-type cost ceiling |
| Derived here | `Papers.Spence1973.rileyFacts` | Market | Positive threshold with slack high incentive |
| Derived here | `Papers.Spence1973.rileyExists` | Market | Support by pessimistic unused wages |
| Derived here | `Papers.Spence1973.leastSignal` | Distinct supported signals | Riley lower bound |
| Cho and Kreps 1987 with MIT 14.126 slides 15-17 | `Papers.Spence1973.Intuitive` | Unused feasible signals | Strict dominance and singleton response tests |
| Cho and Kreps 1987 with MIT 14.126 slides 15-17 | `Papers.Spence1973.Reply` | Payoffs, signal and wage | Restrict wage to surviving types if any |
| Derived here | `Papers.Spence1973.replyTest` | PBE | Equivalence to deterring both after deletion |
| Model convention | `Papers.Spence1973.margin` | Two real payoffs | Common slack of the two strict tests |
| Model convention | `Papers.Spence1973.center` | Two real payoffs | Equalizer signal |
| Derived here | `Papers.Spence1973.balance` | Two real payoffs | Both slacks at equalizer equal margin |
| Derived here | `Papers.Spence1973.sharpMargin` | Any real payoffs and signal | Unique maximum of the minimum slack |
| Derived here | `Papers.Spence1973.criterion` | PBE | Pass exactly for nonpositive margin |
| Derived here | `Papers.Spence1973.poolMargin` | Any common signal | Pool margin independent of signal |
| Derived here | `Papers.Spence1973.separationMargin` | Any high signal | Margin proportional to excess education |
| Derived here | `Papers.Spence1973.selection` | PBE | Criterion equivalent to Riley signals |
| Derived here | `Papers.Spence1973.uniqueOutcome` | Any pair | Refined support exactly at Riley |
| Model convention | `Papers.Spence1973.waste` | Signal pair | Expected real education cost |
| Model convention | `Papers.Spence1973.welfare` | Signal pair | Output less education cost |
| Derived here | `Papers.Spence1973.accounting` | Any pair | Exact gap from costless information |
| Derived here | `Papers.Spence1973.strictLoss` | Nonnegative signals | Strict loss iff some education is positive |
| Derived here | `Papers.Spence1973.efficientSeparator` | Distinct supported signals | Riley uniquely best among separators and strictly costly |
| Derived here | `Papers.Spence1973.excessIdentity` | Any high signal | Margin converts to excess separation cost |
| Model convention | `Papers.Spence1973.crossing` | Market | Pool signal matching Riley cost |
| Derived here | `Papers.Spence1973.crossingFacts` | Market | Crossing strictly inside pooling interval |
| Derived here | `Papers.Spence1973.welfareRank` | Any common signal | Weak welfare ranking at the crossing |
