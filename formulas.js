// The page has several thousand formulas: those of a result are set when it comes near the screen.
(function () {
  var results = Array.prototype.slice.call(document.querySelectorAll("article.result"));
  // MathJax skips this class (mathjax-config.js) when it first goes through the page
  results.forEach(function (result) { result.classList.add("tex2jax_ignore"); });

  var queue;
  function typeset(elements) {
    elements.forEach(function (result) { result.classList.remove("tex2jax_ignore"); });
    queue = queue
      .then(function () { return MathJax.typesetPromise(elements); })
      .catch(function (error) { console.error(error); });
  }

  window.addEventListener("load", function () {
    if (!window.MathJax || !MathJax.startup) return; // MathJax could not be loaded
    queue = MathJax.startup.promise;
    var near = new IntersectionObserver(function (entries) {
      var shown = entries
        .filter(function (entry) { return entry.isIntersecting; })
        .map(function (entry) { return entry.target; });
      shown.forEach(function (result) { near.unobserve(result); });
      if (shown.length) typeset(shown);
    }, { rootMargin: "0px 0px 1500px 0px" });
    results.forEach(function (result) { near.observe(result); });
  });
})();
