// A page can have thousands of formulas: those of a result are set when it comes near the screen, those of a proof
// when it is opened (a closed one has no width to measure). A page without formulas loads MathJax at the first need.
(function () {
  "use strict";
  var SOURCE = "https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-mml-chtml.js";
  var results = Array.prototype.slice.call(document.querySelectorAll("article.result"));
  // MathJax skips this class (mathjax-config.js) when it first goes through the page
  results.concat(Array.prototype.slice.call(document.querySelectorAll("details.proof")))
    .forEach(function (element) { element.classList.add("tex2jax_ignore"); });

  function ready() { return window.MathJax.startup.promise; }
  function start() {
    if (window.MathJax && window.MathJax.startup) return ready();
    var there = document.readyState === "complete" ? null : document.querySelector('script[src="' + SOURCE + '"]');
    return new Promise(function (done, failed) {
      var loaded = function () {
        if (window.MathJax && window.MathJax.startup) done();
        else failed(new Error("MathJax could not be loaded"));
      };
      if (there) { // its script is deferred: it has run when the page is complete
        window.addEventListener("load", loaded);
        return;
      }
      there = document.createElement("script");
      there.src = SOURCE;
      there.onload = loaded;
      there.onerror = function () { failed(new Error("MathJax could not be loaded")); };
      document.head.appendChild(there);
    }).then(ready);
  }
  // Safari does not hold the page still when formulas above change their height
  var still = window.CSS && window.CSS.supports("overflow-anchor", "auto");
  var lines = still ? [] : Array.prototype.slice.call(document.querySelectorAll("article.result h3, article.result dt"));
  function height(element) { return element.getBoundingClientRect().top + window.pageYOffset; } // in the page: the reader may scroll
  function hold() {
    var first = lines.filter(function (line) { return line.getBoundingClientRect().bottom > 60; })[0];
    var top = first && height(first);
    return function () { if (first) window.scrollBy(0, height(first) - top); };
  }
  function open(elements) { // the elements to give to MathJax: one inside another would be set twice
    elements.forEach(function (element) { element.classList.remove("tex2jax_ignore"); });
    return elements.filter(function (element) {
      return !elements.some(function (other) { return other !== element && other.contains(element); });
    });
  }
  function fit(elements) { // a formula in the text does not break: a longer one than the line scrolls on its own
    elements.forEach(function (element) {
      Array.prototype.forEach.call(element.querySelectorAll("mjx-container:not([display])"), function (formula) {
        var line = formula.closest("p, li, dd");
        if (line && line.clientWidth && formula.getBoundingClientRect().width > line.clientWidth) formula.classList.add("wide");
      });
    });
  }

  // The text gets another width with the window or without the menu: the longer formulas are found again.
  var main = document.querySelector("main"), width = main.clientWidth, again = 0;
  if (window.ResizeObserver) new ResizeObserver(function () {
    if (main.clientWidth === width) return;
    width = main.clientWidth;
    window.clearTimeout(again);
    again = window.setTimeout(function () {
      Array.prototype.slice.call(main.querySelectorAll("mjx-container.wide")).forEach(function (formula) { formula.classList.remove("wide"); });
      fit([main]);
    }, 200);
  }).observe(main);

  var queue = Promise.resolve(), starting = null, left = [], notice = null; // left: what waits for MathJax to load
  function mathjax() {
    if (!starting) {
      starting = start();
      starting.catch(function () { starting = null; }); // the next time tries again
    }
    return starting;
  }
  function typeset(elements) {
    if (!elements.length) return;
    queue = queue.then(mathjax).then(function () {
      var all = left.concat(elements);
      left = [];
      say(false);
      all = open(all);
      var release = hold();
      return window.MathJax.typesetPromise(all).then(function () {
        fit(all);
        release();
      });
    }).catch(function (error) {
      console.error(error);
      if (window.MathJax && window.MathJax.startup) return;
      left = left.concat(elements);
      say(true);
    });
  }
  function say(failed) { // at the bottom of the window
    if (notice) notice.parentNode.removeChild(notice);
    notice = null;
    if (!failed) return;
    notice = document.createElement("p");
    notice.className = "notice";
    notice.setAttribute("role", "status");
    notice.textContent = "The formulas could not be loaded. ";
    var again = document.createElement("button");
    again.type = "button";
    again.textContent = "Try again";
    again.addEventListener("click", retry);
    notice.appendChild(again);
    document.body.appendChild(notice);
  }
  function retry() {
    var waiting = left;
    left = [];
    typeset(waiting);
  }
  window.addEventListener("online", retry);

  document.addEventListener("toggle", function (event) {
    if (event.target.open && event.target.matches("details.proof.tex2jax_ignore")) typeset([event.target]);
    if (event.target.open && event.target.matches("details.step")) typeset(waiting(event.target, ".text.tex2jax_ignore"));
  }, true);
  // definitions, and boxes beside the references (results.js)
  document.addEventListener("filled", function (event) {
    if (event.target.matches(".notions, .proof, .preview")) typeset([event.target]);
  });

  function waiting(place, what) { return Array.prototype.slice.call(place.querySelectorAll(what)); }
  var near = new IntersectionObserver(function (entries) {
    var shown = entries.filter(function (entry) { return entry.isIntersecting; })
      .map(function (entry) { return entry.target; });
    shown.forEach(function (result) { near.unobserve(result); });
    typeset(shown);
  }, { rootMargin: "1500px 0px" });
  results.forEach(function (result) { near.observe(result); });
  typeset(waiting(document, "details.proof[open]").concat(waiting(document, "details.step[open] .text.tex2jax_ignore")));

  // On paper: every step of the proofs that are open, and the results that the reader has not come near.
  var unfolded = [];
  window.addEventListener("beforeprint", function () {
    unfolded = waiting(document, "details.proof[open] details.step").filter(function (step) { return !step.open; });
    unfolded.forEach(function (step) { step.open = true; });
    if (!window.MathJax || !window.MathJax.typeset) return;
    var rest = open(waiting(document, "article.tex2jax_ignore, details.proof[open].tex2jax_ignore, details.proof[open] .text.tex2jax_ignore"));
    if (!rest.length) return;
    try { window.MathJax.typeset(rest); } catch (error) { console.error(error); }
  });
  window.addEventListener("afterprint", function () { unfolded.forEach(function (step) { step.open = false; }); });
})();
