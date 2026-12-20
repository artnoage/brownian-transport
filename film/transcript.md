# Can a shortcut change the price of a Brownian path?

[Film](https://github.com/artnoage/brownian-transport/releases/tag/v1.0) · [Proof guide](../paper/brownian-transport.pdf) · [Formal result](../Torus/Result.lean)

English narration by George via ElevenLabs. The pictures illustrate the argument in two dimensions. The result concerns the ranges specified below, starting in dimension three.

## 00:05  The four-centimetre shortcut

Take a drop of blue paint, two centimetres from the left edge of this metre-wide square. I want it here, two centimetres from the right. How far do you have to carry it? Hold that answer for just a second.

Now glue the two edges together. Ninety-six centimetres becomes four. If the price of a trip is the square of its length, that little shortcut makes the trip five hundred and seventy-six times cheaper. Keep an eye on that seam.

Instead of one drop, let a wandering particle lay down paint at a constant rate. Every time it escapes on one side, it reappears on the other. Wait a long time. What would it cost to rearrange all this paint into a perfectly even coat?

You could put a grid over the picture, solve the problem in each little square, and add up the bills. But that would draw a whole network of new seams. Could one clever plan, free to cross every grid line, beat your estimate by a lasting fraction? That question is the heart of this film.

## 01:13  From earthworks to a transport plan

The cost of moving stuff was already a mathematical question in seventeen eighty-one. Gaspard Monge imagined earthworks. You have a mound of soil, a hole of the same volume, and an enormous number of ways to fill it. Which grain goes where?

In the nineteen forties, a change of viewpoint from Leonid Kantorovich made the problem beautifully concrete. Write a table. Each row says where the paint starts. Each column says where it has to end up. An entry tells you how much to send on that particular trip.

Here are three spoonfuls at the left tap and one at the right. Each cup needs two. Try filling the near cups first. Two spoonfuls stay on the left. One stays on the right. Exactly one must travel the whole distance. The row sums and the column sums tell you why.

For each route, multiply the amount by the distance raised to a power we'll call p. Add those numbers and take the lowest possible total. That's the transport cost. When p is two, doubling a distance quadruples the price. When p is a half, the same change costs a factor of only about one point four.

## 02:30  What a Brownian path paints

Now replace the taps with a clock. While the particle is in this patch, the clock runs. Outside, it stops. Add up all the visits. The reading is the amount of paint in the patch. Mathematicians call this rule, applied to every patch, the occupation measure.

The motion is Brownian. In each coordinate, over a short interval, the displacement is a fresh Gaussian random variable. Cut the time step by a factor of four, and the typical step length halves. Follow the same coarse path as we fill in finer and finer detail.

Glue top to bottom as well as left to right. This repeating room is a flat torus. Start uniformly, and at every particular time the particle is uniformly distributed. So the average painting over many experiments is already perfect. How can there be any cost at all?

Because we pay for each painting before averaging the bills. Watch two opposite mistakes cancel when we average the pictures. Neither painter gets a refund. This distinction matters, for example, when a simulation uses the places one long path visited to estimate a spatial average.

## 03:47  Predicting the size of the bill

How small a detail should we inspect? Picture a little box of width epsilon in a world with d coordinates. Its share of the volume is epsilon to the d. In time T, its expected paint is T times that share. A single Brownian visit on this scale lasts roughly epsilon squared.

Divide those two quantities. You get a rough count of visits, T times epsilon to the power d minus two. This is a scaling clue, since visits can cluster. Set the count near one, and a natural length pops out. It's the scale on which gaps and crowded patches are still easy to see.

Try five dimensions, with squared distance. Multiply the running time by eight. Our length halves. The cost per unit of paint should fall by a factor of four. But there's eight times as much paint, so the total bill should double. We can predict a power of time and still miss the actual price.

In twenty twenty-two, Martin Huesmann, Francesco Mattesini and Dario Trevisan obtained upper and lower bounds for a family including this Brownian example. Think of two curves growing at the same rate. The challenge here is to make the two coefficients meet. A permanent gap of even one percent would matter.

## 05:12  The ball and the torus

An earlier idea from Alain-Sol Sznitman's twenty twelve preprint gives us a surprising second experiment. Imagine an endless landscape threaded with Brownian trajectories. Look only inside a ball. A link to this model, called Brownian interlacements, led to a very specific candidate for the missing number.

Start independent particles at random points uniformly spread on the surface of a unit ball. Run each forever in ordinary space. Count every moment spent inside, including returns. A path can wander out and come back. In these dimensions its total time inside is finite with probability one.

In twenty twenty-three, Mauro Mariani and Dario Trevisan proved that the expected ball cost, with the right normalization, approaches a positive constant. For the torus they got the same number as an upper bound on the limiting price. In section one point three, they asked whether it was exact.

Here is their question in our notation. The torus clock is T. For the ball, replace that clock by the number of paths divided by the ball's capacity, and divide the bill by the ball's volume too. Both clocks get the same exponent. Can two such different paintings really have the same price?

## 06:38  Magnifying the landscape

Let's make the small details visible. Enlarge each world until our characteristic length is one. Call the magnification L. A Brownian clock changes by L squared, so we multiply the paint by that factor. Every trip becomes L times longer. And the volume grows by L to the d.

Divide the new bill by the new volume. The factor that remains is exactly the normalization we wanted. On the enlarged torus the clock now reads L to the d, the volume of the room. Our expected paint density is one. We can work with fixed-size boxes while the world grows around them.

Matching densities alone tells us very little. Put four drops in four cells, one in each. Now choose a cell at random and put all four drops there. The expected amount in each cell is identical. In the first picture there's no work. In the second, three drops need to move.

## 07:39  Why the local laws agree

So measure the fluctuations. Put a small detector here and another over there. Count visits in each and multiply the readings. The product picks out pairs of times. Some observations come from a single stretch of a path. Others are so far apart that the particle has forgotten where it was.

The ball experiment gives us a useful way to organize those pairs. Two different particles give the product of their average contributions. For two observations of the same particle, order the times. The expected future time near the second detector, starting at the first one, is recorded by the Green kernel.

On the torus we have just one particle. But its transition density can be written as a flat background plus a part that remembers the starting point. The flat part breaks the chain of dependence. The other part, integrated over time between two points in a fixed spatial window, recovers the free-space kernel in the limit.

Here is the payoff. Take three observations in time order. With two gaps there are four ways to keep or break the connections. The same bookkeeping works for any number of observations. The separated groups on the torus produce the same limiting moments as groups assigned to independent paths on the ball.

A growth bound on those moments pins down the whole joint distribution of the cell masses. And a fine mesh lets us approximate the cost of moving paint. So on either side, the expected cost in any fixed cube of side r approaches the same number. Call it H of r. Each cube keeps its own actual mass.

## 09:25  Merging boxes

Time to try the grid idea. In each box we know how to make the paint uniform at its local density. Put the boxes together. The coat is flat in each one, but the shades along a common edge don't agree. We have created a simpler problem, moving the excess between neighbouring boxes.

Group children into parents of twice the side length. Level the shades in each parent. Repeat. If the extra price at each step shrinks geometrically, we can start with boxes large enough that the entire remaining bill is small. This is why the dimension will matter.

For a box of side s, we can bound the typical mass error by the expression on screen. Divide by the volume to get the relative error. A crude repair moves that excess across the whole box. Its cost per volume decays when p is smaller than the threshold on screen. Subtract two from the dimension, then halve the result. That already covers the requested cases in dimensions three and four.

In higher dimensions, for p at least one, a better move is possible. Shift a little of the paint all along the route. With a positive background, a small density error can be repaired by many short displacements. Taking the p-th root while we add costs leaves a scale exponent of one minus that threshold. That's negative from dimension five on.

## 10:56  A relay and an upper bound

For example, move one spoonful from the first of ten full cups to the last. A direct trip costs eighty-one in squared distance. A relay costs nine. Each middle cup sends its own spoonful one place along and receives another. Same initial and final amounts. No particle has to make two trips.

A real box can be nearly empty. There may be no relay. The proof bounds high moments of the mass error, so boxes with less than half their typical mass become rare enough to pay for directly. And where the grid meets the curved ball, we control a thin collar separately. These details let the merging argument work throughout our range.

Write G for the expected local bill per volume, with a root taken when p is bigger than one. Draw a line at its limiting upper level, lambda. The merging argument says that the limiting upper level of either global bill, in the same units, is at most lambda. We've built a good plan. Now who says there's no better one?

## 12:05  Inside a cheap plan

Suppose a global planner keeps getting a discount, however big the world becomes. Look at one of these cheap plans. Every blue point sends paint to gold destinations. Pick a typical piece of transported mass and zoom in. Along a sequence of larger worlds, can we keep both ends of its trip in view?

A bounded bill helps. Every trip longer than R costs at least R to the p, per unit of mass. So the fraction of paint on such trips is at most the average bill divided by R to the p. Make R large, and there is very little mass that can disappear over the horizon.

There is a subtlety about the word typical. Pick a gold destination uniformly. You see the ordinary landscape. Pick a speck of blue paint, and you are more likely to land in a crowded cell. Watch the sampling frequencies change. Forget this bias, and the plan you recover can have the wrong endpoints.

Keeping both views gives us a limiting transport plan on an infinite random landscape. Its statistics are unchanged by translation. One end has exactly the local occupation law. The other end fills space uniformly. Its mean cost per volume, call it e, is at most the lower limiting global bill, in the original cost units.

And here is a way to catch the supposed discount. Cut a large cube out of that infinite plan. If we can make it a valid plan in the cube with vanishing extra price per volume, the local optimum must be at least as cheap. In twenty twenty-six, work on random matching by Huesmann and Wachtel, and by Goldman and collaborators, developed closely related boundary comparisons.

## 13:57  Where the first repair fails

Return to the seam. A trip from just inside our cube to just outside leaves an unmatched end when we cut. A second trip may leave an opposite end on the far face. The easiest fix is to pair the leftovers, even if they have to cross the entire cube.

Let's see when that works. For a fixed jump length of one, the dangerous layer has thickness one. In a cube of side r its share is roughly one over r. Charge every affected unit a distance comparable to r. The resulting price per volume scales like r to the power p minus one.

Set p to a half. As we enlarge the cube this price goes to zero. Long jumps also work, because the crossing estimate is bounded by an integrable function of the jump's original cost. We can pass to the limit under the average. This finishes the entire range below one.

Now set p to one. The bound stays flat. For p equal to two, it grows. That's a failure of the repair estimate. We still have no evidence of a true discount. What made the estimate so bad? We threw away the direction of every crossing, and then charged for a trip across the room.

## 15:17  A smooth cutoff

Here is the change that works even at one and above. Keep most of each trip deep inside the cube, but fade out the paint we keep as we approach a face. Call the fraction we keep eta. Even in the middle, leave a small fraction unclaimed. That gives the repair some paint to work with.

On a trip from blue y to gold x, retain the fraction chosen at y, provided x is inside. If it lands outside while that fraction is positive, the trip must cross the whole safety margin. At a fixed relative margin these are exceptionally long trips. Their original energy tail pays for replacing the missing part.

The unused blue paint is matched on a separate grid. Make it fine enough that the unused fraction varies by at most a factor of two on each block. A weighted version of our relay estimate keeps the average matching bill proportional to the unused fraction. We can make that fraction as small as we like.

We now have exactly the right total amount, but the gold side has ripples. One final correction must turn that density into the mean shade. Here's the trap. If every tiny ripple is priced as though it had to travel across the entire cube, we're back to the expensive estimate we just escaped.

## 16:38  Two rulers for one repair

So use two rulers. Divide each edge into k pieces. First repair the variations inside those blocks. They only see the short ruler, r divided by k. Then repair the differences between the block averages. They see the long ruler, r. The trick is to prove that these bigger-scale differences are much smaller.

Focus on one block. Compare the fraction that arrived at each gold destination with the fraction the cutoff assigns there. The discrepancy on a trip is eta at the blue end minus eta at the gold end. One trip can add paint. A trip in the opposite direction can take it away. Keep those signs.

The cutoff changes slowly, on scale r. So a jump of length one typically creates a difference of order one over r. The short ruler turns that into one over k, which is wonderful. The long ruler cancels the r completely. To get anything smaller we have to show that the signed differences really do cancel.

Magnify the cutoff near the gold point. A smooth curve looks like its tangent. Multiply the difference in heights by r, and the leading term becomes the slope times the signed jump. In several dimensions, the slope is a gradient, and we take its dot product with the displacement vector.

## 18:04  Why a mirror is not enough

Why should those arrows average to zero? The landscape has the same law in a mirror. A particular transport plan might still prefer one direction. So reflect the landscape and the plan together, bring the reflected rule back to the same landscape, and mix the two rules equally. The cost stays exactly the same. The mean jump is now zero.

That's still not enough. Imagine flipping one coin for the entire universe. Heads, all arrows point right. Tails, all arrows point left. The expected arrow is zero. But look at any one giant painting. Its average arrow has length one. We need spatial cancellation inside a single world.

The missing ingredient is mixing. Far apart, observations of this field become almost independent. For a bounded, centered observation, square the spatial average. Most pairs of cells are far apart, so their correlations are small. Nearby pairs are a shrinking fraction of all pairs. The average therefore dies away in mean square.

We use the mean movement prescribed by the plan in each cell, as a function of the landscape. This prevents a hidden global coin from surviving. Truncate large movements, apply the bounded argument, and then use the finite p-th moment to remove the truncation. That gives cancellation in precisely the power we need.

## 19:36  Cancellation without an extra moment

There's one more wrinkle. The gradient changes across a block. Freeze it on a finer grid. Now each piece asks for a constant times an average arrow, and that tends to zero as the room grows. Then refine the grid. Smoothness controls the error of freezing. Cells clipped by the faces occupy a vanishing fraction.

And what about the space between the curve and its tangent? The scaled Taylor error is bounded by a constant times the squared jump length divided by r. Raise that to p and you seem to need the moment of order twice p. Our plan only promises a moment of order p. This is a real danger at the last step.

Use two different estimates. The quadratic one is excellent for a fixed jump as r grows. A second, linear bound keeps even the longest jumps under control. Take the smaller. It goes to zero for each fixed jump, while its p-th power is bounded by a constant times the energy we already have. That's dominated convergence.

Here's the order of choices. Pick a thin margin so that little paint is left over. Then choose a fine repair grid to make the short-ruler bill small. Hold both choices fixed while the world grows. The signed long-ruler bill now vanishes. We never needed to know how fast the field mixes.

## 21:03  Closing the inequalities

Let's put all the prices back in the same units. The highest limiting global price is at most lambda, by merging. The infinite plan costs at most the lowest limiting global price. And repairing that plan proves lambda is at most its price. Follow the inequalities round the loop. There is no room for a discount.

Why is the number positive? A zero-cost plan could only move paint a distance of zero. That would make the occupation measure identical to ordinary volume. But even in the limiting picture the paint fluctuates. The proof detects patches near the path that catch more paint than their volume would allow.

There is a bonus. We initially used an upper limiting level for the cube prices. Could they keep dipping below it? Choose a torus whose enlarged side is exactly twice your chosen cube side, then four times, then eight, and so on. Every floor tile fits. We get to choose the clock because torus time is real.

Run the comparison along that sequence. For the higher powers, the global limit is bounded by the chosen local price plus an error that vanishes as the chosen side grows. The powers below one have a related argument on the ball. So the local prices converge too. You can measure the same constant in three different ways.

## 22:30  The theorem and its limits

Here is the exact scope. In dimension three the power is strictly between zero and one half. In dimension four it's strictly between zero and one. From dimension five on, every positive power works. The moving pictures used two dimensions so we could see the mechanism. The theorem makes no claim in dimension two.

This is a statement about expected costs. It doesn't give a decimal value for the constant, or guarantee the same limit for each individual path. The historical upper bound and the ball limit came from Mariani and Trevisan. The step we needed was to rule out a cheaper global strategy.

Our team used Codex, Gemini and Hermes to turn this argument into a proof in Lean. In the formal development, the case below one was finished first. Then came the higher-power correction. We checked the full statement, replayed the proof in Lean's kernel, and checked a separate single file against the original problem.

So what about that first drop? Four centimetres really is a bargain. A seam can change one trip enormously. What it can't do, in this limit, is lower the leading price of the whole painting. If you'd like to follow any step all the way to the proof, the paper, the code and this film are together at the address on screen.
